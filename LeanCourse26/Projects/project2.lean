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

lemma even_of_three_pow_mod_four_eq_one (l : ℕ) (h : 3^l % 4 = 1): l ∈ evens := by
  by_contra hneven
  have hlodd : l ∈ odds := Nat.not_even_iff_odd.mp hneven -- TODO: Das muss auch noch so gemacht werden in Zeile 35 und 36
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
  -- have hb_umf : 2^a * (2^(b-a) - 1) = 2 := by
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



  theorem abs_two_pow_sub_three_pow_eq_one_iff (k l : ℕ) (h : |(2 : ℤ)^k - 3^l| = 1) :
  (k = 1 ∧ l = 0) ∨ (k = 1 ∧ l = 1) ∨ (k = 2 ∧ l = 1) ∨ (k = 3 ∧ l = 2):= by
    










  -- by_cases hazero : a = 0
  -- · rw [hazero] at h
  --   simp at h
  --   have hb :
  -- ·
lemma two_to_the_k_eq_zero_mod_8 (k : ℕ) (h: k ≥ 3) : 2^ k % 8 = 0 := by
  have h2 : (k - 3) + 3 = k := by exact Nat.sub_add_cancel h
  calc 2^k % 8 = 2^3 * 2^(k-3) % 8 := by rw [pow_mul_pow_sub 2 h]
       _ = 8 * 2^(k-3) % 8 := by rw[← Nat.pow_add']
       _ = 0 := by simp


