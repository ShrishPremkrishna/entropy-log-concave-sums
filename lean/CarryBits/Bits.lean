import Mathlib

/-!
# Products of generating polynomials of bits, and a compactness argument
-/

open Finset Polynomial Filter Topology

namespace CarryBits

/-- The generating polynomial of a bit with success probability `q`. -/
noncomputable def bit (q : ℝ) : ℝ[X] := C (1 - q) + C q * X

/-- The generating polynomial of a sum of independent bits. -/
noncomputable def bits {m : ℕ} (q : Fin m → ℝ) : ℝ[X] := ∏ i, bit (q i)

/-- A nonnegative multiple of the generating polynomial of a sum of `m` independent bits. -/
def Bitlike (m : ℕ) (Q : ℝ[X]) : Prop :=
  ∃ c : ℝ, ∃ q : Fin m → ℝ, 0 ≤ c ∧ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ Q = C c * bits q

@[simp] theorem eval_one_bit (q : ℝ) : (bit q).eval 1 = 1 := by simp [bit]

@[simp] theorem eval_one_bits {m : ℕ} (q : Fin m → ℝ) : (bits q).eval 1 = 1 := by
  simp [bits, eval_prod]

theorem natDegree_bit_le (q : ℝ) : (bit q).natDegree ≤ 1 := by
  unfold bit; compute_degree

theorem natDegree_bits_le {m : ℕ} (q : Fin m → ℝ) : (bits q).natDegree ≤ m := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum fun i (_ : i ∈ univ) => natDegree_bit_le (q i)

theorem bits_cons {m : ℕ} (x : ℝ) (q : Fin m → ℝ) :
    bits (Fin.cons x q : Fin (m + 1) → ℝ) = bit x * bits q := by
  simp [bits, Fin.prod_univ_succ]

theorem Bitlike.zero (m : ℕ) : Bitlike m 0 :=
  ⟨0, fun _ => 0, le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩

theorem Bitlike.linear_mul {m : ℕ} {Q : ℝ[X]} (hQ : Bitlike m Q) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) : Bitlike (m + 1) ((C α + C β * X) * Q) := by
  obtain ⟨c, q, hc, hq, rfl⟩ := hQ
  rcases (add_nonneg hα hβ).eq_or_lt' with h | h
  · obtain rfl : α = 0 := by linarith
    obtain rfl : β = 0 := by linarith
    simpa using Bitlike.zero (m + 1)
  · refine ⟨(α + β) * c, Fin.cons (β / (α + β)) q, by positivity, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨by positivity, (div_le_one h).2 (by linarith)⟩
      · simpa using hq i
    · have : (C α + C β * X : ℝ[X]) = C (α + β) * bit (β / (α + β)) := by
        rw [bit, mul_add, ← C_mul, ← mul_assoc, ← C_mul]
        congr 3 <;> field_simp
        ring
      rw [bits_cons, this, C_mul]; ring

theorem Bitlike.succ {m : ℕ} {Q : ℝ[X]} (hQ : Bitlike m Q) : Bitlike (m + 1) Q := by
  simpa using hQ.linear_mul zero_le_one le_rfl

theorem Bitlike.mono {m l : ℕ} (hml : m ≤ l) {Q : ℝ[X]} (hQ : Bitlike m Q) : Bitlike l Q := by
  induction l, hml using Nat.le_induction with
  | base => exact hQ
  | succ l _ ih => exact ih.succ

theorem Bitlike.const {c : ℝ} (hc : 0 ≤ c) : Bitlike 0 (C c) :=
  ⟨c, fun _ => 0, hc, fun _ => ⟨le_rfl, zero_le_one⟩, by simp [bits]⟩

/-- A polynomial with positive leading factor and zeros `-u i ≤ 0`. -/
theorem Bitlike.of_prod {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {u : ℕ → ℝ} (hu : ∀ i < m, 0 ≤ u i) :
    Bitlike m (C c * ∏ i ∈ range m, (X + C (u i))) := by
  induction m with
  | zero => simpa using Bitlike.const hc
  | succ m ih =>
    have := (ih fun i hi => hu i (by omega)).linear_mul (hu m (by omega)) zero_le_one
    rw [prod_range_succ]
    convert this using 1
    simp; ring

/-- The parameters of the bits depend only on the polynomial up to a constant of value one. -/
theorem Bitlike.exists_bits {m : ℕ} {Q : ℝ[X]} (hQ : Bitlike m Q) :
    ∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ Q = C (Q.eval 1) * bits q := by
  obtain ⟨c, q, -, hq, rfl⟩ := hQ
  exact ⟨q, hq, by simp⟩

theorem continuous_coeff_bits {m : ℕ} (k : ℕ) :
    Continuous fun q : Fin m → ℝ => (bits q).coeff k := by
  have hbit : ∀ (i : Fin m) (l : ℕ), Continuous fun q : Fin m → ℝ => (bit (q i)).coeff l := by
    intro i l
    rcases l with _ | l
    · have e : (fun q : Fin m → ℝ => (bit (q i)).coeff 0) = fun q => 1 - q i := by
        ext q; simp [bit, mul_coeff_zero]
      rw [e]
      exact continuous_const.sub (continuous_apply i)
    · have e : (fun q : Fin m → ℝ => (bit (q i)).coeff (l + 1)) =
          fun q => q i * (X : ℝ[X]).coeff (l + 1) := by
        ext q
        rw [bit, coeff_add, coeff_C_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero l), zero_add]
      rw [e]
      exact (continuous_apply i).mul continuous_const
  unfold bits
  induction (univ : Finset (Fin m)) using Finset.induction_on generalizing k with
  | empty => simp only [prod_empty]; exact continuous_const
  | insert i s hi ih =>
    simp only [prod_insert hi, coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hbit i x.1).mul (ih x.2)

/-- The class is closed under limits of coefficients. This replaces Hurwitz's theorem. -/
theorem Bitlike.of_tendsto {m : ℕ} {Q : ℕ → ℝ[X]} {R : ℝ[X]} (hQ : ∀ n, Bitlike m (Q n))
    (hR : ∀ k, Tendsto (fun n => (Q n).coeff k) atTop (𝓝 (R.coeff k))) : Bitlike m R := by
  choose c q hc hq he using hQ
  have hdeg : ∀ n, (Q n).natDegree ≤ m := fun n => by
    rw [he]; exact (natDegree_C_mul_le _ _).trans (natDegree_bits_le _)
  have hcsum : ∀ n, c n = ∑ k ∈ range (m + 1), (Q n).coeff k := fun n => by
    have h1 : (Q n).eval 1 = c n := by rw [he]; simp
    rw [← h1, eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg n))]
    simp
  have hclim : Tendsto c atTop (𝓝 (∑ k ∈ range (m + 1), R.coeff k)) := by
    rw [funext hcsum]
    exact tendsto_finsetSum _ fun k _ => hR k
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨q', hq', φ, hφ, hlim⟩ := hK.tendsto_subseq (x := q) fun n i _ => hq n i
  refine ⟨_, q', ge_of_tendsto' hclim hc, fun i => hq' i trivial, ?_⟩
  ext k
  refine tendsto_nhds_unique ((hR k).comp hφ.tendsto_atTop) ?_
  rw [coeff_C_mul]
  have h1 := (hclim.comp hφ.tendsto_atTop).mul (((continuous_coeff_bits k).tendsto q').comp hlim)
  refine h1.congr fun n => ?_
  simp only [Function.comp]
  rw [he (φ n), coeff_C_mul]

end CarryBits
