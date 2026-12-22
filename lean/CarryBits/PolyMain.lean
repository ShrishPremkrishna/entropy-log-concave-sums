import CarryBits.PolyStatement
import CarryBits.Limit

/-!
# Theorem 2.1
-/

open Polynomial Finset

namespace CarryBits

/-- The polynomials in the decomposition of `F` are its sections. -/
theorem eq_sec {r : ℕ} (hr : 0 < r) {F : ℝ[X]} {G : ℕ → ℝ[X]}
    (h : F = ∑ j ∈ range r, X ^ j * (G j).comp (X ^ r)) {j : ℕ} (hj : j < r) :
    G j = sec r F j := by
  ext k
  rw [coeff_sec hr, h, finsetSum_coeff, sum_eq_single j]
  · rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left j _), Nat.add_sub_cancel,
      ← expand_eq_comp_X_pow, coeff_expand_mul' hr]
  · intro i hi hij
    have hi := mem_range.1 hi
    rw [coeff_X_pow_mul', ← expand_eq_comp_X_pow]
    split_ifs with hle
    · rw [coeff_expand hr, ite_eq_right]
      rintro ⟨d, hd⟩
      have h1 : r * k + j = r * d + i := by omega
      have h2 := congrArg (· % r) h1
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h2
      exact hij h2.symm
    · rfl
  · intro hj'
    exact absurd (mem_range.2 hj) hj'

theorem Bitlike.zeros {m : ℕ} {Q : ℝ[X]} (hQ : Bitlike m Q) :
    Q = 0 ∨ ∀ z : ℂ, aeval z Q = 0 → ∃ x : ℝ, x ≤ 0 ∧ z = x := by
  obtain ⟨c, q, -, hq, rfl⟩ := hQ
  rcases eq_or_ne c 0 with rfl | hc
  · left; simp
  right
  intro z hz
  rw [map_mul, aeval_C, bits, map_prod] at hz
  have hc' : (algebraMap ℝ ℂ) c ≠ 0 := by simpa using hc
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.1 ((mul_eq_zero.1 hz).resolve_left hc')
  have e : (1 - (q i : ℂ)) + q i * z = 0 := by simpa [bit] using hi
  have hq0 : q i ≠ 0 := fun h => by rw [h] at e; simp at e
  have hq0' : (q i : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hpos : 0 < q i := lt_of_le_of_ne (hq i).1 hq0.symm
  refine ⟨-((1 - q i) / q i), ?_, ?_⟩
  · have := div_nonneg (show 0 ≤ 1 - q i by linarith [(hq i).2]) hpos.le
    linarith
  · push_cast
    field_simp
    linear_combination e

/-- **Theorem 2.1.** -/
theorem sections_theorem : SectionsStatement := by
  intro n r P hr hP ⟨E, hE, hs⟩ G hG j hj
  rw [eq_sec (by omega) hG hj]
  refine (bitlike_sec hr (fun i => (hP i).2.1) (fun i => (hP i).2.2) hE (fun i hi => ?_)
    hj).zeros
  rcases hs i hi with h | ⟨α, β, h⟩
  · exact Or.inl ⟨(hP i).2.1, (hP i).2.2, h.1, h.2, (hP i).1⟩
  · right
    have hr0 : ¬ r = 0 := by omega
    have h0 : (P i).coeff 0 = α := by
      rw [h, coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega),
        mul_zero, add_zero]
    have h1 : (P i).coeff r = β := by
      rw [h, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, ite_eq_right hr0, ite_eq_left rfl,
        mul_one, zero_add]
    rw [h0, h1]; exact h

end CarryBits
