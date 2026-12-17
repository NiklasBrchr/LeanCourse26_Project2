module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
#click_suggestions


def evens : Set ℕ := {n : ℕ | Even n}
def odds : Set ℕ := {n : ℕ | Odd n}

#click_suggestions

lemma three_pow_mod_eight (l : ℕ) : 3^l % 8 = 1 ∨ 3^l % 8 = 3 := by
  by_cases h : l ∈ evens
  · have h_even : ∃ (m : ℕ), l = 2 * m := by exact(even_iff_exists_two_nsmul l).mp h
    left
    obtain ⟨m, hm⟩ := h_even
    rw[hm]
    rw[pow_mul]
    simp
    rw[Nat.pow_mod]
    simp

  · have hlodds : l ∈ odds := Nat.not_even_iff_odd.mp h
    have hodds : ∃ (m : ℕ), l = 2 * m + 1 := by exact Odd.exists_bit1 hlodds
    right
    obtain ⟨m, hm⟩ := hodds
    rw[hm]
    rw [Nat.pow_succ]
    rw[pow_mul]
    simp
    rw [Nat.mul_mod]
    rw[Nat.pow_mod]
    simp


lemma two_to_the_k_eq_zero_mod_8 (k : ℕ) (h: k ≥ 3) : 2^ k % 8 = 0 := by
  have h2 : (k - 3) + 3 = k := by exact Nat.sub_add_cancel h
  calc 2^k % 8 = 2^3 * 2^(k-3) % 8 := by rw [pow_mul_pow_sub 2 h]
       _ = 8 * 2^(k-3) % 8 := by rw[← Nat.pow_add']
       _ = 0 := by simp

lemma even_of_three_pow_mod_four_eq_one (l : ℕ) (h : 3^l % 4 = 1): l ∈ evens := by
  by_contra hneven
  have hlodd : l ∈ odds := Nat.not_even_iff_odd.mp hneven
  have hml : ∃ (m : ℕ), l = 2 * m + 1 := by exact Odd.exists_bit1 hlodd
  obtain ⟨m, hm⟩ := hlodd
  rw [hm] at h
  rw [pow_succ, pow_mul] at h
  simp at h
  rw [Nat.mul_mod, Nat.pow_mod] at h
  simp at h


#check Nat.pow_lt_pow_iff_right
#check mul_sub
#check Nat.even_pow
#check Nat.pow_right_injective
#check Nat.one_le_two_pow
#check Nat.pow_eq_self_iff

lemma eq_of_two_pow_eq_two_pow_add_two (a b : ℕ) (h : 2^b = 2^a + 2): a = 1 ∧ b = 2 := by
  have ha : 2^b > 2^a := by rw [h]; simp
  have hobv : 1 < 2 := by trivial
  have hba : b > a := (Nat.pow_lt_pow_iff_right hobv).mp ha
  have hbaequ : b ≥ a := by omega
  have haba := calc
    2 = 2^b - 2^a := by omega
    _ = 2^a * 2^(b - a) - 2^a := by rw [pow_mul_pow_sub 2 hbaequ]
    _ = 2^a * 2^(b - a) - 2^a * 1 := by simp
    _ = 2^a * (2^(b-a) - 1) := by rw [← Nat.mul_sub]
  by_cases hazero : a = 0
  · rw [hazero] at h
    simp at h
    have hb := calc
      b > a := hba
      _ = 0 := hazero
    have hb' : b ≥ 1 := hb
    have hb'' : b ≠ 0 := by omega
    have hthreeodd : 3 ∈ odds := ⟨1, rfl⟩ -- 1 is the m s. t. 3 = 2 * m + 1
    have htwopoweven : 2^b ∈ evens := (Nat.even_pow).mpr ⟨⟨1, rfl⟩, hb''⟩
    have h' : 2^b ≠ 3 := by
      intro h''
      rw [h''] at htwopoweven
      exact (Nat.not_even_iff_odd.mpr hthreeodd) htwopoweven
    contradiction
  · push Not at hazero
    have ha : a ≥ 1 := by omega
    have htwoa : 2^a ≥ 2 := by exact Nat.le_self_pow hazero 2
    have habnzero : b - a ≠ 0 := by omega
    have htwoba : 2^(b - a) ≥ 2 := by exact Nat.le_self_pow habnzero 2
    have htwobaone : 2^(b - a) - 1 ≥ 1 := by omega
    have h_only_two_iff : 2^a = 2 ∧ 2^(b-a) - 1 = 1 := by
      generalize hx : 2 ^ a = x at *
      generalize hy : 2 ^ (b - a) - 1 = y at *
      -- key : 2 = x * y, h1 : x ≥ 2, h2 : y ≥ 1
      have hx2 : x = 2 := by nlinarith
      have hy1 : y = 1 := by subst hx2; omega
      refine ⟨hx2, hy1⟩
    obtain ⟨h2a, h2ba⟩ := h_only_two_iff
    have h2obv : 2 ≥ 2 := by trivial
    have ha1 : a = 1 := by exact (Nat.pow_eq_self_iff h2obv).mp h2a
    constructor
    · exact ha1
    · rw [ha1] at h2ba
      simp at h2ba
      have hb1 : b - 1 = 1 := (Nat.pow_eq_self_iff hobv).mp h2ba
      simp at hb1
      exact hb1



#check Int.add_emod
#check Nat.pow_eq_self_iff
#check abs_eq
#loogle
#check Nat.Prime.pow_eq_iff
#check Nat.dvd_prime_pow


theorem abs_two_pow_sub_three_pow_eq_one_ifff (k l : ℕ) (h : |(2 : ℤ)^k - 3^l| = 1) :
(k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 1) ∨ (k = 3 ∧ l = 2):= by
  obtain hA | hB := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h
  · have h' : 2^k = 3^l + 1 := by
      have : (2:ℤ)^k = 3^l + 1 := by linarith
      exact_mod_cast this
    have hl : 3^l % 8 = 1 ∨ 3^l % 8 = 3 := three_pow_mod_eight l
    obtain hl1 | hl2 := hl
    · have h2 : (3^l + 1) % 8 = 2 := by omega
      rw [← h'] at h2
      have hnzero : 2^k % 8 ≠ 0 := by omega
      have hk : k ≤ 2 := by
        by_contra hkn2
        push Not at hkn2
        have hk3 : k ≥ 3 := hkn2
        have hwid : 2 ^ k % 8 = 0 := two_to_the_k_eq_zero_mod_8  k hk3
        contradiction
      by_cases hk0 : k = 0
      · rw [hk0] at h'
        simp at h'
      · by_cases hk1 : k = 1
        · rw [hk1] at h'
          simp at h'
          left
          refine ⟨hk1, h'⟩
        · push Not at *
          have hk2 : k = 2 := by omega
          rw [hk2] at h'
          simp at h'
          have hl : l = 1 := by omega
          right
          right
          left
          refine ⟨hk2, hl⟩
    · have h2 : (3^l + 1) % 8 = 4 := by omega
      rw [← h'] at h2
      have hnzero : 2^k % 8 ≠ 0 := by omega
      have hk : k ≤ 2 := by
        by_contra hkn2
        push Not at hkn2
        have hk3 : k ≥ 3 := hkn2
        have hwid : 2 ^ k % 8 = 0 := two_to_the_k_eq_zero_mod_8  k hk3
        contradiction
      by_cases hk0 : k = 0
      · rw [hk0] at h'
        simp at h'
      · by_cases hk1 : k = 1
        · rw [hk1] at h'
          simp at h'
          left
          refine ⟨hk1, h'⟩
        · push Not at *
          have hk2 : k = 2 := by omega
          rw [hk2] at h'
          simp at h'
          have hl : l = 1 := (Nat.pow_eq_self_iff (by norm_num)).mp h'
          right
          right
          left
          refine ⟨hk2, hl⟩
  · have h' : 3^l = 2^k + 1 := by
      have : (3:ℤ)^l = 2^k + 1 := by linarith
      exact_mod_cast this
    by_cases hk0 : k = 0
    · rw [hk0] at h'
      simp at h'
      have hwid : 3^l ≠ 2 := by
        have hobv : 3 ≠ 2 := by norm_num
        have h2p : Nat.Prime 2 := by trivial
        by_contra hwid'
        have hwid'' : 3 = 2 ∧ l = 1 := (Nat.Prime.pow_eq_iff h2p).mp hwid'
        obtain ⟨hwid1, hwid2⟩ := hwid''
        contradiction
      exfalso
      contradiction
    · by_cases hk1 : k = 1
      · rw [hk1] at h'
        simp at h'
        have h3p : Nat.Prime 3 := by trivial
        have hwow : 3 = 3 ∧ l = 1 := (Nat.Prime.pow_eq_iff (h3p)).mp h'
        obtain ⟨hobv', hl⟩ := hwow
        right
        left
        refine ⟨hk1, hl⟩
      · push Not at *
        --push Not at hk1
        have hk2 : k ≥ 2 := by omega
        have h4t2k : 4 ∣ 2^k := by
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk2
          rw [pow_add]
          omega
        have h2k1mod41 : (2^k + 1) % 4 = 1 := by omega
        rw [← h'] at h2k1mod41
        have hlevens : l ∈ evens := even_of_three_pow_mod_four_eq_one l h2k1mod41
        have hleven : ∃ (m : ℕ), l = 2 * m := by exact(even_iff_exists_two_nsmul l).mp hlevens
        obtain ⟨m, hl2m⟩ := hleven
        have h'' : (2 : ℤ)^k = 3^l - 1 := by linarith
        rw [hl2m] at h''
        have hbin : (3 : ℤ)^(2 * m) - 1 = (3^m - 1) * (3^m + 1) := by ring
        rw [hbin] at h''
        have hmin1 : m ≥ 1 := by
          by_contra heq0
          push Not at heq0
          have hzero : m = 0 := by omega
          rw[hzero] at h''
          simp at h''
        -- have hpos : 0 < 3^m -1 := by
        --   have : m ≠ 0 := by
        --     omega
        --   have hl1: 1 < 3^m := by
        --     exact Nat.one_lt_pow this (by norm_num)
        --   omega
        -- have hN'' :  2 ^ k = (3 ^ m - 1) * (3 ^ m + 1) := by
        --   exact_mod_cast h''
        have h2p : Nat.Prime 2 := by trivial
        have h1le : 1 ≤ 3^m := Nat.one_le_pow _ _ (by norm_num)
        have hN'' : 2 ^ k = (3 ^ m - 1) * (3 ^ m + 1) := by
          have : ((2 ^ k : ℕ) : ℤ) = (((3 ^ m - 1) * (3 ^ m + 1) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub h1le]
            push_cast
            exact h''
          exact_mod_cast this
        have hdiv2a : (3^m - 1) ∣ 2^k := by exact ⟨(3^m +1), hN''⟩
        have hprim_powa : ∃ a ≤ k, 3^m - 1 = 2^a := (Nat.dvd_prime_pow h2p).mp hdiv2a
        rw[Nat.mul_comm] at hN''
        have hdiv2b : (3^m + 1) ∣ 2^k := by exact ⟨(3^m -1), hN''⟩
        have hprim_powb : ∃ b ≤ k, 3^m + 1 = 2^b := (Nat.dvd_prime_pow h2p).mp hdiv2b
        obtain ⟨a, ak, ha⟩ := hprim_powa
        obtain ⟨b, bk, hb⟩ := hprim_powb
        have hhaeqhb : (3 ^ m - 1) + 2 = 3 ^ m + 1 := by omega
        have bhqeahh : 3 ^ m + 1 =  (3 ^ m - 1) + 2 := hhaeqhb.symm
        rw[ha, hb] at bhqeahh
        have hgoal : a = 1 ∧ b = 2 := eq_of_two_pow_eq_two_pow_add_two a b bhqeahh
        rw[hgoal.1] at ha
        rw[hgoal.2] at hb
        simp at ha
        have hm1 : m = 1 := by
          have h3p : Nat.Prime 3 := by trivial
          have hwow : 3 = 3 ∧ m = 1 := (Nat.Prime.pow_eq_iff (h3p)).mp ha
          exact hwow.2
        rw[hm1] at hl2m
        simp at hl2m
        rw[hm1] at hN''
        simp at hN''
        have heq3: k = 3 := by
            have h8 : 2^k = 2^3 := by                     --rw [hN'']
              norm_num
              exact hN''
            exact Nat.pow_right_injective (le_refl 2) h8
        right
        right
        right
        refine ⟨heq3, hl2m⟩
    











-- theorem abs_two_pow_sub_three_pow_eq_one_iff (k l : ℕ) (h : |(2 : ℤ)^k - 3^l| = 1) :
-- (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 1) ∨ (k = 3 ∧ l = 2):= by
--   by_cases h' : 2^k = 3^l + 1
--   · have hl : 3^l % 8 = 1 ∨ 3^l % 8 = 3 := three_pow_mod_eight l
--     -- have h'' : 2^k - 1 = 3^l := by
--     --   rw [h']
--     --   simp
--     obtain hl1 | hl2 := hl
--     · --rw [← h''] at hl1
--       have h2 : (3^l + 1) % 8 = 2 := by omega
--       rw [← h'] at h2
--       have hnzero : 2^k % 8 ≠ 0 := by omega
--       have hk : k ≤ 2 := by
--         by_contra hkn2
--         push Not at hkn2
--         have hk3 : k ≥ 3 := hkn2
--         have hwid : 2 ^ k % 8 = 0 := two_to_the_k_eq_zero_mod_8  k hk3
--         contradiction
--       by_cases hk0 : k = 0
--       · rw [hk0] at h'
--         simp at h'
--       · by_cases hk1 : k = 1
--         · rw [hk1] at h'
--           simp at h'
--           left
--           refine ⟨hk1, h'⟩
--         · push Not at *
--           have hk2 : k = 2 := by omega
--           rw [hk2] at h'
--           simp at h'
--           have hl : l = 1 := by omega
--           right
--           right
--           left
--           refine ⟨hk2, hl⟩
--     · have h2 : (3^l + 1) % 8 = 4 := by omega
--       rw [← h'] at h2
--       have hnzero : 2^k % 8 ≠ 0 := by omega
--       have hk : k ≤ 2 := by
--         by_contra hkn2
--         push Not at hkn2
--         have hk3 : k ≥ 3 := hkn2
--         have hwid : 2 ^ k % 8 = 0 := two_to_the_k_eq_zero_mod_8  k hk3
--         contradiction
--       by_cases hk0 : k = 0
--       · rw [hk0] at h'
--         simp at h'
--       · by_cases hk1 : k = 1
--         · rw [hk1] at h'
--           simp at h'
--           left
--           refine ⟨hk1, h'⟩
--         · push Not at *
--           have hk2 : k = 2 := by omega
--           rw [hk2] at h'
--           simp at h'
--           have hl : l = 1 := (Nat.pow_eq_self_iff (by norm_num)).mp h'
--           right
--           right
--           left
--           refine ⟨hk2, hl⟩
--   · push Not at *
--     have h'' : (3 : ℤ)^l = 2^k + 1 := by
--       have hor : (2 : ℤ)^k - 3^l = 1 ∨ (2 : ℤ)^k - 3^l = -1 := (abs_eq (by norm_num)).mp h
--       obtain hwid | hbew := hor
--       · have hwid' : (2 : ℤ)^k = 3^l + 1 := by omega
--         exfalso
--         apply h'
--         exact_mod_cast hwid'
--       · have hgut : 3^l = 2^k + 1 := by
--           norm_cast at hbew
