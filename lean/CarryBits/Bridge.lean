import CarryBits.Statement
import CarryBits.Bits

/-!
# From random variables to polynomials
-/

open Finset Polynomial MeasureTheory ProbabilityTheory

namespace CarryBits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem law_nonneg (Y : Ω → ℕ) (k : ℕ) : 0 ≤ law P Y k := measureReal_nonneg

theorem measurableSet_eq {Y : Ω → ℕ} (hY : Measurable Y) (k : ℕ) :
    MeasurableSet {ω | Y ω = k} := hY (measurableSet_singleton k)

theorem law_eq_zero {Y : Ω → ℕ} {r k : ℕ} (hY : ∀ ω, Y ω ≤ r) (hk : r < k) : law P Y k = 0 := by
  have : {ω | Y ω = k} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := hY ω; omega
  rw [law, this]; simp

/-- The generating polynomial of a variable with values in `{0, …, r}`. -/
noncomputable def gen (P : Measure Ω) (r : ℕ) (Y : Ω → ℕ) : ℝ[X] :=
  ∑ k ∈ range (r + 1), monomial k (law P Y k)

theorem coeff_gen {r : ℕ} {Y : Ω → ℕ} (hY : ∀ ω, Y ω ≤ r) (k : ℕ) :
    (gen P r Y).coeff k = law P Y k := by
  rw [gen, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [sum_ite_eq' (range (r + 1)) k]
  split_ifs with h
  · rfl
  · exact (law_eq_zero hY (by simpa [Nat.lt_succ_iff] using h)).symm

theorem natDegree_gen_le (P : Measure Ω) (r : ℕ) (Y : Ω → ℕ) : (gen P r Y).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hk)

theorem sum_law [IsProbabilityMeasure P] {Y : Ω → ℕ} (hm : Measurable Y) {r : ℕ}
    (hY : ∀ ω, Y ω ≤ r) : ∑ k ∈ range (r + 1), law P Y k = 1 := by
  have h : (⋃ k ∈ range (r + 1), {ω | Y ω = k}) = Set.univ := by
    ext ω; simpa [Nat.lt_succ_iff] using hY ω
  unfold law
  rw [← measureReal_biUnion_finset, h]
  · simp
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    simp only [Set.mem_ofPred_eq] at h1 h2
    omega
  · exact fun k _ => measurableSet_eq hm k

theorem law_add [IsProbabilityMeasure P] {Y Y' : Ω → ℕ} (hY : Measurable Y)
    (hY' : Measurable Y') (h : IndepFun Y Y' P) (k : ℕ) :
    law P (fun ω => Y ω + Y' ω) k = ∑ x ∈ antidiagonal k, law P Y x.1 * law P Y' x.2 := by
  have e : {ω | Y ω + Y' ω = k} =
      ⋃ x ∈ antidiagonal k, {ω | Y ω = x.1} ∩ {ω | Y' ω = x.2} := by
    ext ω
    simp only [Set.mem_ofPred_eq, HasAntidiagonal.mem_antidiagonal, Set.mem_iUnion, Set.mem_inter_iff,
      exists_prop, Prod.exists]
    exact ⟨fun h => ⟨_, _, h, rfl, rfl⟩, fun ⟨a, b, h, h1, h2⟩ => by omega⟩
  unfold law
  rw [e, measureReal_biUnion_finset]
  · refine sum_congr rfl fun x _ => ?_
    have := h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x.1)
      (measurableSet_singleton x.2)
    simp only [measureReal_def]
    rw [← ENNReal.toReal_mul]
    exact congrArg _ this
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun ω h1 h2 => hab ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · exact fun x _ => (measurableSet_eq hY _).inter (measurableSet_eq hY' _)

/-- The law of a sum of independent variables is given by the product polynomial. -/
theorem law_sum [IsProbabilityMeasure P] {n r : ℕ} {X : Fin n → Ω → ℕ}
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (hr : ∀ i ω, X i ω ≤ r) (k : ℕ) :
    law P (fun ω => ∑ i, X i ω) k = (∏ i, gen P r (X i)).coeff k := by
  have main : ∀ s : Finset (Fin n), ∀ k,
      law P (fun ω => ∑ i ∈ s, X i ω) k = (∏ i ∈ s, gen P r (X i)).coeff k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro k
      simp only [sum_empty, prod_empty, coeff_one, law]
      by_cases h : k = 0
      · subst h; simp
      · simp [h, Ne.symm h]
    | insert a s ha ih =>
      intro k
      simp only [sum_insert ha, prod_insert ha]
      have hind : IndepFun (X a) (fun ω => ∑ i ∈ s, X i ω) P := by
        have := (hi.indepFun_finsetSum_of_notMem hm ha).symm
        convert this using 1
        ext ω; simp
      rw [law_add (hm a) (Finset.measurable_sum _ fun i _ => hm i) hind, coeff_mul]
      exact sum_congr rfl fun x _ => by rw [coeff_gen (hr a), ih]
  exact main univ k

/-- The bits with parameters `q`, realized on a finite product space. -/
theorem isSumOfBits_bits {m : ℕ} (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    IsSumOfBits m (bits q).coeff := by
  let μ : Fin m → Measure Bool := fun i =>
    ENNReal.ofReal (1 - q i) • Measure.dirac false + ENNReal.ofReal (q i) • Measure.dirac true
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [(hq i).2]) (hq i).1]; simp⟩
  let B : Fin m → (Fin m → Bool) → ℕ := fun i ω => (ω i).toNat
  have hB : ∀ i, Measurable (B i) := fun i => measurable_of_countable _
  have hind : iIndepFun B (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ b => Bool.toNat b) fun i => (measurable_of_countable _).aemeasurable
  have hle : ∀ i ω, B i ω ≤ 1 := fun i ω => Bool.toNat_le _
  refine ⟨Fin m → Bool, inferInstance, Measure.pi μ, B, inferInstance, hB, hind, hle, fun k => ?_⟩
  rw [law_sum hB hind hle, bits]
  suffices e : ∀ i, gen (Measure.pi μ) 1 (B i) = bit (q i) by simp only [e]
  intro i
  have hl : ∀ b : Bool, law (Measure.pi μ) (B i) b.toNat = (μ i).real {b} := fun b => by
    have e : {ω : Fin m → Bool | B i ω = b.toNat} = Function.eval i ⁻¹' ({b} : Set Bool) := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, Set.mem_singleton_iff]
      cases b <;> cases ω i <;> simp
    have e' := (measurePreserving_eval μ i).measure_preimage
      (MeasurableSet.singleton b).nullMeasurableSet
    rw [law, e, measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal e'
  have h0 := hl false
  have h1 := hl true
  simp only [Bool.toNat_false, Bool.toNat_true] at h0 h1
  have e0 : (μ i).real {false} = 1 - q i := by
    simp [μ, measureReal_def, ENNReal.toReal_ofReal, (hq i).2]
  have e1 : (μ i).real {true} = q i := by
    simp [μ, measureReal_def, ENNReal.toReal_ofReal, (hq i).1]
  rw [gen, sum_range_succ, sum_range_one, h0, h1, e0, e1, bit, ← C_mul_X_pow_eq_monomial,
    ← C_mul_X_pow_eq_monomial]
  simp

end CarryBits
