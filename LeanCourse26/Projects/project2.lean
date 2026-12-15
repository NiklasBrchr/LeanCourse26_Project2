module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
#click_suggestions


def evens : Set ℕ := {n : ℕ | Even n}
def odds : Set ℕ := {n : ℕ | Odd n}

example : evensᶜ = odds := by
  ext n
  simp [evens, odds]

lemma evens_complement_is_odds : evensᶜ = odds := by
  ext n
  simp [evens, odds]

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

lemma two_to_the_k_eq_zero_mod_8 (k : ℕ) (h: k ≥ 3) : 2^ k % 8 = 0 := by
  have h2 : (k - 3) + 3 = k := by exact Nat.sub_add_cancel h
  calc 2^k % 8 = 2^3 * 2^(k-3) % 8 := by rw [pow_mul_pow_sub 2 h]
       _ = 8 * 2^(k-3) % 8 := by rw[← Nat.pow_add']
       _ = 0 := by simp


