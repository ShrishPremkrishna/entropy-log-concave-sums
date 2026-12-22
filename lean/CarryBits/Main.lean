import CarryBits.Bridge
import CarryBits.Entropy

/-!
# Theorem 1.1 and Corollary 1.2
-/

open Finset Polynomial MeasureTheory ProbabilityTheory

namespace CarryBits

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem eval_gen {Y : Ω → ℕ} (hm : Measurable Y) {r : ℕ} (hY : ∀ ω, Y ω ≤ r) :
    (gen P r Y).eval 1 = 1 := by
  rw [← sum_coeff_of_eval (natDegree_gen_le P r Y), ← sum_law (P := P) hm hY]
  exact sum_congr rfl fun k _ => coeff_gen hY k

/-- Endpoint laws have generating polynomials `α + β X ^ r`. -/
theorem gen_endpoint {Y : Ω → ℕ} (hm : Measurable Y) {r : ℕ} (hr : 0 < r) (hY : ∀ ω, Y ω ≤ r)
    (h : law P Y 0 + law P Y r = 1) :
    gen P r Y = C (law P Y 0) + C (law P Y r) * X ^ r := by
  have hs := sum_law (P := P) hm hY
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ'] at hs
  have h0 : ∑ k ∈ range r, law P Y (k + 1) = 0 := by linarith
  have h1 := (sum_eq_zero_iff_of_nonneg fun k _ => law_nonneg Y (k + 1)).1 h0
  ext k
  rw [coeff_gen hY, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  rcases k with _ | k
  · simp
  · rcases lt_trichotomy k r with hk | hk | hk
    · rw [h1 k (mem_range.2 hk)]; simp [hk.ne]
    · subst hk; simp
    · rw [law_eq_zero hY (by omega)]; simp [hk.ne']

theorem gen_lc {Y : Ω → ℕ} (hm : Measurable Y) {r : ℕ} (hY : ∀ ω, Y ω ≤ r)
    (h : LogConcave (law P Y)) : LCPoly r (gen P r Y) := by
  refine ⟨natDegree_gen_le P r Y, fun k => ?_, fun a b c => ?_, fun k => ?_, fun h0 => ?_⟩
  · rw [coeff_gen hY]; exact law_nonneg Y k
  · rw [coeff_gen hY, coeff_gen hY, coeff_gen hY]; exact h.1 a b c
  · rw [coeff_gen hY, coeff_gen hY, coeff_gen hY]; exact h.2 k
  · have := eval_gen (P := P) hm hY
    rw [h0] at this; simp at this

variable {n r : ℕ} {X : Fin n → Ω → ℕ}

theorem Admissible.bitlike (hr : 2 ≤ r) (h : Admissible P n r X) {j : ℕ} (hj : j < r) :
    Bitlike (if j = 0 then n else n - 1) (sec r (∏ i, gen P r (X i)) j) := by
  obtain ⟨E, hE, hs⟩ := h.shape
  refine bitlike_sec hr (fun i => natDegree_gen_le P r (X i))
    (fun i k => by rw [coeff_gen (h.le i)]; exact law_nonneg _ _) hE (fun i hi => ?_) hj
  rcases hs i hi with h1 | h1
  · exact Or.inl (gen_lc (h.measurable i) (h.le i) h1)
  · right
    rw [coeff_gen (h.le i), coeff_gen (h.le i)]
    exact gen_endpoint (h.measurable i) (by omega) (h.le i) h1

omit [IsProbabilityMeasure P] in
theorem Admissible.sum_le (h : Admissible P n r X) (ω : Ω) : ∑ i, X i ω ≤ n * r := by
  simpa using sum_le_sum fun i (_ : i ∈ univ) => h.le i ω

omit [IsProbabilityMeasure P] in
theorem Admissible.measurable_sum (h : Admissible P n r X) : Measurable fun ω => ∑ i, X i ω :=
  Finset.measurable_sum _ fun i _ => h.measurable i

theorem natDegree_prod_gen (P : Measure Ω) (r : ℕ) (X : Fin n → Ω → ℕ) :
    (∏ i, gen P r (X i)).natDegree ≤ n * r := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum fun i (_ : i ∈ univ) => natDegree_gen_le P r (X i)

end

/-- **Theorem 1.1.** -/
theorem carry_theorem : CarryStatement := by
  intro Ω _ P _ n r X hr h j hj hpos
  have hr0 : 0 < r := by omega
  set A : Set Ω := {ω | (∑ i, X i ω) % r = j} with hA
  have hAm : MeasurableSet A :=
    ((measurable_of_countable fun m : ℕ => m % r).comp h.measurable_sum)
      (measurableSet_singleton j)
  have hprob : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hpos
  obtain ⟨q, hq, hsec⟩ := (h.bitlike hr hj).exists_bits
  set c := (sec r (∏ i, gen P r (X i)) j).eval 1
  have hK : Measurable fun ω => (∑ i, X i ω) / r :=
    (measurable_of_countable fun m : ℕ => m / r).comp h.measurable_sum
  have hKn : ∀ ω, (∑ i, X i ω) / r ≤ n := fun ω =>
    Nat.div_le_of_le_mul (by rw [mul_comm]; exact h.sum_le ω)
  have key : ∀ k, law (P[|A]) (fun ω => (∑ i, X i ω) / r) k =
      (P.real A)⁻¹ * c * (bits q).coeff k := fun k => by
    have e : A ∩ {ω | (∑ i, X i ω) / r = k} = {ω | ∑ i, X i ω = r * k + j} := by
      ext ω
      simp only [hA, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← h1, ← h2]; exact (Nat.div_add_mod _ _).symm
      · intro h1
        rw [h1]
        exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj],
          by rw [Nat.mul_add_div hr0, Nat.div_eq_of_lt hj, add_zero]⟩
    have e2 := law_sum (P := P) h.measurable h.independent h.le (r * k + j)
    rw [← coeff_sec hr0, hsec, coeff_C_mul] at e2
    rw [law, measureReal_def, cond_apply hAm, e, ENNReal.toReal_mul, ENNReal.toReal_inv,
      mul_assoc, ← e2]
    rfl
  have hone : (P.real A)⁻¹ * c = 1 := by
    have h1 := sum_law (P := P[|A]) hK hKn
    simp only [key] at h1
    rw [← mul_sum, sum_coeff_bits (by split_ifs <;> omega) q, mul_one] at h1
    exact h1
  have hfinal : law (P[|A]) (fun ω => (∑ i, X i ω) / r) = (bits q).coeff := by
    ext k; rw [key, hone, one_mul]
  rw [hfinal]
  exact isSumOfBits_bits q hq

theorem core_coeff {r : ℕ} (a b : ℝ) {k : ℕ} (hk : k ≤ r) :
    (core r a b).coeff k = if k = 0 ∨ k = r then a / 2 else b := by
  rw [core, coeff_ofCoeff, ite_eq_left hk]

/-- **Corollary 1.2.** -/
theorem entropy_theorem : EntropyStatement := by
  intro Ω _ P _ n r X hn hr h
  have hr0 : 0 < r := by omega
  set F := ∏ i, gen P r (X i) with hF
  have hlaw : ∀ k, law P (fun ω => ∑ i, X i ω) k = F.coeff k :=
    law_sum h.measurable h.independent h.le
  have hd : F.natDegree ≤ n * r := natDegree_prod_gen P r X
  have hent : entropy (law P fun ω => ∑ i, X i ω) =
      ∑ m ∈ range (r * (n + 1)), Real.negMulLog (F.coeff m) := by
    rw [entropy_eq_sum (N := r * (n + 1))]
    · simp only [hlaw]
    · intro k hk
      rw [hlaw, coeff_eq_zero_of_natDegree_lt (by nlinarith)]
  have h1 : F.eval 1 = 1 := by
    rw [hF, eval_prod]; exact prod_eq_one fun i _ => eval_gen (h.measurable i) (h.le i)
  obtain ⟨hle, hiff⟩ := entropy_bound hr hn hd h1 fun j hj => h.bitlike hr hj
  rw [hent]
  refine ⟨hle, hiff.trans ⟨fun he => ?_, ?_⟩⟩
  · obtain ⟨a, hfair, hcore⟩ := factors_eq hr0 hn (fun i => natDegree_gen_le P r (X i))
      (fun i k => by rw [coeff_gen (h.le i)]; exact law_nonneg _ _)
      (fun i => eval_gen (h.measurable i) (h.le i)) he
    refine ⟨a, fun i hi => ⟨?_, ?_⟩, ?_, ?_, fun k hk hkr => ?_⟩
    · rw [← coeff_gen (h.le i), hfair i hi, coeff_fair hr0]; simp
    · rw [← coeff_gen (h.le i), hfair i hi, coeff_fair hr0]; simp
    · rw [← coeff_gen (h.le a), hcore, core_coeff _ _ (by omega), ite_eq_left (Or.inl rfl),
        div_div, mul_comm (Z n r)]
    · rw [← coeff_gen (h.le a), hcore, core_coeff _ _ le_rfl, ite_eq_left (Or.inr rfl),
        div_div, mul_comm (Z n r)]
    · rw [← coeff_gen (h.le a), hcore, core_coeff _ _ hkr.le, ite_eq_right (by omega)]
  · rintro ⟨a, hfair, h0, hr', hmid⟩
    have e1 : ∀ i ≠ a, gen P r (X i) = fair r := fun i hi => by
      obtain ⟨h2, h3⟩ := hfair i hi
      rw [gen_endpoint (h.measurable i) hr0 (h.le i) (by rw [h2, h3]; norm_num), h2, h3, fair]
    have e2 : gen P r (X a) =
        core r (Real.exp (CarryBits.h n) / Z n r) (Real.exp (CarryBits.h (n - 1)) / Z n r) := by
      ext k
      rw [coeff_gen (h.le a)]
      rcases Nat.lt_or_ge r k with hk | hk
      · rw [law_eq_zero (h.le a) hk, core, coeff_ofCoeff, ite_eq_right (by omega)]
      · rw [core_coeff _ _ hk, div_div, mul_comm (Z n r)]
        split_ifs with hk'
        · rcases hk' with rfl | rfl
          · exact h0
          · exact hr'
        · exact hmid k (by omega) (by omega)
    rw [hF, ← mul_prod_erase univ _ (mem_univ a), e2,
      prod_congr rfl fun i hi => e1 i (ne_of_mem_erase hi), prod_const,
      card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, mul_comm]
    rfl

theorem sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (ν : ι → Measure α)
    (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_apply, ih]

/-- Independent variables with prescribed laws on `{0, …, r}`. -/
theorem realize {n r : ℕ} (c : Fin n → ℕ → ℝ) (hc : ∀ i k, 0 ≤ c i k)
    (h1 : ∀ i, ∑ k ∈ range (r + 1), c i k = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → ℕ),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ (∀ i ω, X i ω ≤ r) ∧
        ∀ i, ∀ k ≤ r, law P (X i) k = c i k := by
  let μ : Fin n → Measure (Fin (r + 1)) := fun i =>
    ∑ k : Fin (r + 1), ENNReal.ofReal (c i k) • Measure.dirac k
  have hμ1 : ∀ i (k : Fin (r + 1)), μ i {k} = ENNReal.ofReal (c i k) := fun i k => by
    simp only [μ, sum_measure_apply, smul_apply, smul_eq_mul]
    rw [sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => ⟨by
    simp only [μ, sum_measure_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [Fin.sum_univ_eq_sum_range fun k => ENNReal.ofReal (c i k),
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => hc i k, h1]
    simp⟩
  refine ⟨Fin n → Fin (r + 1), inferInstance, Measure.pi μ, fun i ω => (ω i : ℕ), inferInstance,
    fun i => measurable_of_countable _,
    iIndepFun_pi (X := fun _ (b : Fin (r + 1)) => (b : ℕ)) fun i =>
      (measurable_of_countable _).aemeasurable,
    fun i ω => Nat.lt_succ_iff.1 (ω i).2, fun i k hk => ?_⟩
  have e : {ω : Fin n → Fin (r + 1) | ((ω i : Fin (r + 1)) : ℕ) = k} =
      Function.eval i ⁻¹' ({⟨k, Nat.lt_succ_iff.2 hk⟩} : Set (Fin (r + 1))) := by
    ext ω; simp [Fin.ext_iff]
  have e' := (measurePreserving_eval μ i).measure_preimage
    (MeasurableSet.singleton (⟨k, Nat.lt_succ_iff.2 hk⟩ : Fin (r + 1))).nullMeasurableSet
  rw [hμ1] at e'
  rw [law, e, measureReal_def]
  exact (congrArg ENNReal.toReal e').trans (ENNReal.toReal_ofReal (hc i _))

/-- The bound is attained. -/
theorem attained_theorem : AttainedStatement := by
  intro n r hn hr
  have hr0 : 0 < r := by omega
  have hZ := Z_pos (n := n) (show 1 ≤ r by omega)
  let a : Fin n := ⟨0, hn⟩
  let cf : ℕ → ℝ := (fair r).coeff
  let cq : ℕ → ℝ :=
    (core r (Real.exp (h n) / Z n r) (Real.exp (h (n - 1)) / Z n r)).coeff
  have hends : ∀ f : ℕ → ℝ, ∑ k ∈ range (r + 1), f k =
      f 0 + ∑ k ∈ range (r - 1), f (k + 1) + f r := fun f => by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ', Nat.add_sub_cancel]; ring
  have hq0 : cq 0 = Real.exp (h n) / (2 * Z n r) := by
    simp only [cq]
    rw [core_coeff _ _ (by omega), ite_eq_left (Or.inl rfl), div_div, mul_comm (Z n r)]
  have hqr : cq r = Real.exp (h n) / (2 * Z n r) := by
    simp only [cq]
    rw [core_coeff _ _ le_rfl, ite_eq_left (Or.inr rfl), div_div, mul_comm (Z n r)]
  have hqk : ∀ k, 0 < k → k < r → cq k = Real.exp (h (n - 1)) / Z n r := fun k h1 h2 => by
    simp only [cq]
    rw [core_coeff _ _ h2.le, ite_eq_right (by omega)]
  have hf : ∀ k, cf k = if k = 0 ∨ k = r then 1 / 2 else 0 := coeff_fair hr0
  obtain ⟨Ω, _, P, X, hP, hm, hi, hle, hlaw⟩ := realize (r := r)
    (fun i : Fin n => if i = a then cq else cf)
    (fun i k => by
      split_ifs
      · rcases Nat.lt_or_ge r k with hk | hk
        · simp only [cq]
          rw [core, coeff_ofCoeff, ite_eq_right (by omega)]
        · simp only [cq]
          rw [core_coeff _ _ hk]
          split_ifs <;> positivity
      · rw [hf]; split_ifs <;> norm_num)
    (fun i => by
      split_ifs
      · rw [hends, hq0, hqr, sum_congr rfl fun k hk => hqk (k + 1) (by omega)
          (by have := mem_range.1 hk; omega)]
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega)]
        have : Real.exp (h n) + (r - 1) * Real.exp (h (n - 1)) = Z n r := rfl
        field_simp
        push_cast
        linarith
      · rw [hends, sum_eq_zero fun k hk => ?_]
        · rw [hf, hf]; simp; norm_num
        · rw [hf, ite_eq_right (by have := mem_range.1 hk; omega)])
  have hadm : Admissible P n r X := by
    refine ⟨hm, hi, hle, {a}, by simp, fun i hia => Or.inr ?_⟩
    have hia : i ≠ a := by simpa using hia
    rw [EndpointLaw, hlaw i 0 (by omega), hlaw i r le_rfl]
    simp only [hia, ite_false, hf]
    simp; norm_num
  refine ⟨Ω, _, P, X, hP, hadm, ((entropy_theorem Ω P n r X hn hr hadm).2).2
    ⟨a, fun i hia => ?_, ?_, ?_, fun k h1 h2 => ?_⟩⟩
  · rw [hlaw i 0 (by omega), hlaw i r le_rfl]
    simp [hia, hf]
  · rw [hlaw a 0 (by omega)]; simpa using hq0
  · rw [hlaw a r le_rfl]; simpa using hqr
  · rw [hlaw a k h2.le]; simpa using hqk k h1 h2

end CarryBits
