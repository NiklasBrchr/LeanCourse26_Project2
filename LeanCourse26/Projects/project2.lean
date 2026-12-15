module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real


def evens : Set ℕ := {n : ℕ | Even n}
def odds : Set ℕ := {n : ℕ | Odd n}

#click_suggestions

lemma if_l_is_in_evens_complement_then_it_is_in_odds (l : ℕ) (h: l ∈ evensᶜ): l ∈ odds := by
  simp [odds]
  exact Nat.not_even_iff_odd.mp h

lemma l_not_in_even_then_it_is_in_a_complement (l : ℕ) (h: l ∉ evens): l ∈ evensᶜ := by
  exact (Set.mem_compl_iff evens l).mpr h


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

  · have hec : l ∈ evensᶜ := l_not_in_even_then_it_is_in_a_complement l h
    -- Hier einfacher machen wie in Zeile 50
    have hlodds : l ∈ odds := if_l_is_in_evens_complement_then_it_is_in_odds l hec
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

lemma eq_of_two_pow_eq_two_pow_add_two (a b : ℕ) (h : 2^b = 2^a + 2): a = 1 ∧ b = 2 := by
  have ha : 2^b > 2^a := by rw [h]; simp
  have hobv : 1 < 2 := by trivial
  have hba : b > a := (Nat.pow_lt_pow_iff_right hobv).mp ha
  


  -- by_cases hazero : a = 0
  -- · rw [hazero] at h
  --   simp at h
  --   have hb :
  -- ·
