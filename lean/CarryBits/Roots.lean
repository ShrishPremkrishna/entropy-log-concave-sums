import CarryBits.Sections
import CarryBits.Bits

/-!
# Tracking the zeros of the sections (Step 1 in the proof of Theorem 2.1)
-/

open Finset Polynomial Filter Topology

namespace CarryBits

theorem alt_roots {f : ℝ → ℝ} (hf : Continuous f) {x : ℕ → ℝ} {M : ℕ}
    (hx : ∀ i < M, x i < x (i + 1)) (hs : ∀ i ≤ M, 0 < (-1) ^ i * f (x i)) :
    ∃ u : ℕ → ℝ, ∀ i < M, x i < u i ∧ u i < x (i + 1) ∧ f (u i) = 0 := by
  have : ∀ i, ∃ y, i < M → x i < y ∧ y < x (i + 1) ∧ f y = 0 := by
    intro i
    by_cases hi : i < M
    · have h1 := hs i hi.le
      have h2 := hs (i + 1) hi
      rw [pow_succ] at h2
      have hc : ContinuousOn (fun y => (-1) ^ i * f y) (Set.Icc (x i) (x (i + 1))) :=
        (continuous_const.mul hf).continuousOn
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' (hx i hi).le hc
        (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by
          show (-1 : ℝ) ^ i * f (x (i + 1)) < 0
          linarith, h1⟩)
      have hy1 : (-1 : ℝ) ^ i * f y = 0 := hy0
      exact ⟨y, fun _ => ⟨hy.1, hy.2,
        (mul_eq_zero.1 hy1).resolve_left (pow_ne_zero _ (by norm_num))⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose u hu using this
  exact ⟨u, hu⟩

theorem pos_aux {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra hb
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.1 hb)))

theorem lt_of_steps {x : ℕ → ℝ} {M : ℕ} (hx : ∀ i < M, x i < x (i + 1)) {i j : ℕ} (hij : i < j)
    (hj : j ≤ M) : x i < x j := by
  induction j, hij using Nat.le_induction with
  | base => exact hx i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (hx j (by omega))

theorem le_of_steps {x : ℕ → ℝ} {M : ℕ} (hx : ∀ i < M, x i < x (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ M) : x i ≤ x j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (lt_of_steps hx h hj).le

/-- A polynomial of degree at most `M` with `M` known zeros. -/
theorem factor {Q : ℝ[X]} {M : ℕ} (hd : Q.natDegree ≤ M) {u : ℕ → ℝ}
    (hu : ∀ i j, i < j → j < M → u i < u j) (hz : ∀ i < M, Q.eval (-u i) = 0) :
    Q = C (Q.coeff M) * ∏ i ∈ range M, (X + C (u i)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simpa using eq_C_of_natDegree_le_zero hd
  have hmon : (∏ i ∈ range M, (X + C (u i))).Monic := monic_prod_of_monic _ _ fun i _ =>
    monic_X_add_C _
  have hdeg : (∏ i ∈ range M, (X + C (u i))).natDegree = M := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]; simp
  rw [← sub_eq_zero]
  have hinj : Set.InjOn (fun i => -u i) (range M : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    simp only [neg_inj] at hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hu i j h hj).ne
    · exact h
    · exact absurd hij.symm (hu j i h hi).ne
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((range M).image fun i => -u i) ?_ ?_
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    rw [eval_sub, hz i (mem_range.1 hi), eval_mul, eval_prod, prod_eq_zero hi (by simp)]
    simp
  · rw [card_image_of_injOn hinj, card_range]
    suffices hle : (Q - C (Q.coeff M) * ∏ i ∈ range M, (X + C (u i))).natDegree ≤ M - 1 by omega
    refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [coeff_sub, coeff_C_mul]
    rcases eq_or_lt_of_le (show M ≤ k by omega) with rfl | h
    · have : (∏ i ∈ range M, (X + C (u i))).coeff M = 1 := by
        have := hmon.coeff_natDegree; rwa [hdeg] at this
      rw [this]; ring
    · have h2 : (∏ i ∈ range M, (X + C (u i))).coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact h)
      rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), h2]
      ring

theorem prod_sign {M k : ℕ} (hk : k ≤ M) {u : ℕ → ℝ} {y : ℝ} (h1 : ∀ i < k, u i < y)
    (h2 : ∀ i, k ≤ i → i < M → y < u i) : 0 < (-1) ^ k * ∏ i ∈ range M, (-y + u i) := by
  rw [← prod_range_mul_prod_Ico _ hk, ← mul_assoc]
  refine mul_pos ?_ (prod_pos fun i hi => ?_)
  · have : (-1 : ℝ) ^ k * ∏ i ∈ range k, (-y + u i) = ∏ i ∈ range k, (y - u i) := by
      have h : (-1 : ℝ) ^ k = ∏ _i ∈ range k, (-1 : ℝ) := by simp
      rw [h, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by ring
    rw [this]
    exact prod_pos fun i hi => by have := h1 i (mem_range.1 hi); linarith
  · have := mem_Ico.1 hi
    linarith [h2 i this.1 this.2]

/-- The sign at `-y` for large `y`. -/
theorem exists_large {Q : ℝ[X]} {M : ℕ} (hd : Q.natDegree ≤ M) (hc : 0 < Q.coeff M) (b : ℝ) :
    ∃ y > b, 0 < (-1) ^ M * Q.eval (-y) := by
  have hdeg : Q.natDegree = M := le_antisymm hd (le_natDegree_of_ne_zero hc.ne')
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨b + 1, by linarith, ?_⟩
    rw [eq_C_of_natDegree_le_zero hd]
    simpa using hc
  · have h1 : (-1 : ℝ) ^ M ≠ 0 := by simp
    have hR : Tendsto (fun y => (C ((-1 : ℝ) ^ M) * Q.comp (-X)).eval y) atTop atTop := by
      refine tendsto_atTop_of_leadingCoeff_nonneg (P := C ((-1 : ℝ) ^ M) * Q.comp (-X)) ?_ ?_
      · rw [degree_C_mul h1, ← natDegree_pos_iff_degree_pos, natDegree_comp_neg_X, hdeg]
        exact hM
      · rw [leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq, hdeg, ← mul_assoc,
          ← mul_pow]
        simpa [leadingCoeff, hdeg] using hc.le
    obtain ⟨y, hy, hy'⟩ := ((hR.eventually_gt_atTop 0).and (eventually_gt_atTop b)).exists
    exact ⟨y, hy', by simpa using hy⟩

/-- If the two extreme terms of the convolution vanish, the others decide the sign. -/
theorem conv_mid {r : ℕ} (hr : 2 ≤ r) {p : ℕ → ℝ} (hp : ∀ k ≤ r, 0 < p k) {a : ℤ → ℝ} {j : ℤ}
    (h0 : a j = 0) (h1 : a (j - r) = 0) {τ : ℝ}
    (h : ∀ k : ℕ, 0 < k → k < r → 0 < τ * a (j - k)) : 0 < τ * conv r p a j := by
  rw [conv, mul_sum]
  refine sum_pos' (fun k hk => ?_) ⟨1, by simp; omega, ?_⟩
  · have hk := mem_range.1 hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [h0]
    · rcases eq_or_lt_of_le (show k ≤ r by omega) with rfl | hkr
      · simp [h1]
      · have := mul_pos (hp k (by omega)) (h k hk0 hkr)
        linarith
  · have := mul_pos (hp 1 (by omega)) (h 1 one_pos (by omega))
    linarith

/-- The induction hypothesis on a product of `m` factors. -/
structure Inv (r m : ℕ) (F : ℝ[X]) : Prop where
  pos : PosCoeff r m F
  one : ∀ s > 0, OneChange r fun j => val r s j F
  roots : ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ i < m, x i < x (i + 1)) ∧
    ∀ i < m, val r (x (i + 1)) 0 F = 0 ∧
      ∀ j : ℕ, 0 < j → j < r → 0 < (-1) ^ i * val r (x (i + 1)) j F

theorem val_zero_eq {r : ℕ} (hr : 0 < r) (s : ℝ) (F : ℝ[X]) :
    val r s 0 F = (sec r F 0).eval (-s) := by
  simpa using val_eq_eval hr s (j := 0) hr F

/-- The sign of the zeroth section between its zeros. -/
theorem sign_between {r m : ℕ} (hr : 0 < r) {F : ℝ[X]} (hF : PosCoeff r m F) {x : ℕ → ℝ}
    (hx : ∀ i < m, x i < x (i + 1)) (hz : ∀ i < m, val r (x (i + 1)) 0 F = 0) {k : ℕ}
    (hk : k ≤ m) {y : ℝ} (h1 : x k < y) (h2 : k < m → y < x (k + 1)) :
    0 < (-1) ^ k * val r y 0 F := by
  have hs := hF.sec_zero hr
  rw [val_zero_eq hr, factor (u := fun i => x (i + 1)) hs.1
    (fun i j hij hj => lt_of_steps hx (by omega) (by omega))
    (fun i hi => by rw [← val_zero_eq hr]; exact hz i hi)]
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  have := prod_sign (u := fun i => x (i + 1)) (y := y) hk
    (fun i hi => (le_of_steps hx (by omega) hk).trans_lt h1)
    (fun i hi hi' => (h2 (by omega)).trans_le (le_of_steps hx (by omega) (by omega)))
  have h3 := mul_pos (hs.2 m le_rfl) this
  linarith

theorem Inv.step_zero {r m : ℕ} (hr : 2 ≤ r) {p F : ℝ[X]} (hF : PosCoeff r m F)
    (hp : PosCoeff r 1 p) {x : ℕ → ℝ} (h0 : x 0 = 0) (hx : ∀ i < m, x i < x (i + 1))
    (hz : ∀ i < m, val r (x (i + 1)) 0 F = 0 ∧
      ∀ j : ℕ, 0 < j → j < r → 0 < (-1) ^ i * val r (x (i + 1)) j F) :
    ∃ y : ℕ → ℝ, y 0 = 0 ∧ (∀ i < m + 1, y i < y (i + 1)) ∧
      (∀ i < m + 1, val r (y (i + 1)) 0 (p * F) = 0) ∧ (∀ i ≤ m, x i < y (i + 1)) ∧
        ∀ i < m, y (i + 1) < x (i + 1) := by
  have hr0 : 0 < r := by omega
  have hs := (hp.mul hF).sec_zero hr0
  obtain ⟨b, hb, hbs⟩ := exists_large hs.1 (hs.2 _ le_rfl) (x m)
  let x' : ℕ → ℝ := fun i => if i ≤ m then x i else b
  have hx' : ∀ i < m + 1, x' i < x' (i + 1) := fun i hi => by
    simp only [x']
    rw [ite_eq_left (by omega)]
    split_ifs with h
    · exact hx i (by omega)
    · obtain rfl : i = m := by omega
      exact hb
  have hf : Continuous fun s : ℝ => (sec r (p * F) 0).eval (-s) :=
    (sec r (p * F) 0).continuous.comp continuous_neg
  obtain ⟨u, hu⟩ := alt_roots hf hx' fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have := hs.2 0 (by omega)
      simp only [x', Nat.zero_le, ite_true, h0]
      simpa [coeff_zero_eq_eval_zero] using this
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [x']
      split_ifs with h
      · obtain ⟨hz0, hzj⟩ := hz i (by omega)
        have hpos : 0 < x (i + 1) := h0 ▸ lt_of_steps hx (by omega) h
        rw [← val_zero_eq hr0, val_mul _ _ (by simpa using hp.1)]
        refine conv_mid hr (fun k hk => hp.2 k (by simpa using hk)) hz0 ?_ fun k hk hkr => ?_
        · rw [val_sub hr0 hpos, hz0, mul_zero]
        · have h1 := hzj (r - k) (by omega) (by omega)
          have h2 := val_sub hr0 hpos F ((r - k : ℕ) : ℤ)
          rw [show (((r - k : ℕ) : ℤ) - r) = 0 - k by omega] at h2
          rw [h2, pow_succ]
          have := mul_pos hpos h1
          linarith
      · obtain rfl : i = m := by omega
        exact hbs
  refine ⟨fun i => if i = 0 then 0 else u (i - 1), by simp, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    split_ifs with h
    · subst h
      have := (hu 0 hi).1
      simpa [x', h0] using this
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hu i (by omega)).2.1.trans (hu (i + 1) hi).1
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    rw [val_zero_eq hr0]
    exact (hu i hi).2.2
  · have := (hu i (by omega)).1
    simpa [x', hi] using this
  · have := (hu i (by omega)).2.1
    simpa [x', Nat.succ_le_of_lt hi] using this

theorem Inv.step {r m : ℕ} (hr : 2 ≤ r) {p F : ℝ[X]} (hF : Inv r m F) (hp : PosCoeff r 1 p)
    (hlc : ∀ k, k + 2 ≤ r → p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2) :
    Inv r (m + 1) (p * F) := by
  have hr0 : 0 < r := by omega
  have hp1 : p.natDegree ≤ r := by simpa using hp.1
  have sl := fun (s : ℝ) (hs : 0 < s) => sign_lemma hr hs (val_sub hr0 hs F)
    (fun k hk => hp.2 k (by simpa using hk)) hlc (hF.one s hs)
  obtain ⟨x, h0, hx, hz⟩ := hF.roots
  obtain ⟨y, hy0, hy, hyz, hxy, hyx⟩ := Inv.step_zero hr hF.pos hp h0 hx hz
  refine ⟨hp.mul hF.pos, fun s hs => ?_, y, hy0, hy, fun i hi => ⟨hyz i hi, fun j hj hjr => ?_⟩⟩
  · have := (sl s hs).1
    rwa [show conv r p.coeff (fun j => val r s j F) = fun j => val r s j (p * F) from
      funext fun j => (val_mul s j hp1 F).symm] at this
  · have hs : 0 < y (i + 1) := hy0 ▸ lt_of_steps hy (by omega) hi
    have h1 := hyz i hi
    rw [val_mul _ _ hp1] at h1 ⊢
    have h2 := (sl _ hs).2 0 h1 j hj hjr
    rw [zero_add] at h2
    have h3 := sign_between hr0 hF.pos hx (fun i hi => (hz i hi).1) (show i ≤ m by omega)
      (hxy i (by omega)) (hyx i)
    have h4 := mul_pos h3 h2
    set A := val r (y (i + 1)) 0 F
    refine pos_aux (a := A * A) ?_ (mul_self_nonneg A)
    linarith

theorem Inv.base {r : ℕ} (hr : 2 ≤ r) {g : ℝ[X]} (hg : PosCoeff r 1 g) : Inv r 1 g := by
  have hr0 : 0 < r := by omega
  have e0 : ∀ s, val r s 0 g = g.coeff 0 - s * g.coeff r := fun s => by
    rw [val_zero_eq hr0, eval_eq_sum_range' (Nat.lt_succ_of_le (hg.sec_zero hr0).1),
      sum_range_succ, sum_range_one, coeff_sec hr0, coeff_sec hr0]
    simp; ring
  have ej : ∀ s, ∀ j : ℕ, 0 < j → j < r → val r s j g = g.coeff j := fun s j hj hjr => by
    have := (hg.sec_pos (m := 0) hj hjr).1
    rw [val_eq_eval hr0 s hjr, eq_C_of_natDegree_le_zero this, eval_C, coeff_sec hr0]
    simp
  have p0 : 0 < g.coeff 0 := hg.2 0 (by omega)
  have pr : 0 < g.coeff r := hg.2 r (by omega)
  have pj : ∀ s, ∀ i : ℤ, 0 < i → i < r → 0 < val r s i g := fun s i hi hir => by
    lift i to ℕ using hi.le
    rw [ej s i (by omega) (by omega)]
    exact hg.2 i (by omega)
  refine ⟨hg, fun s hs => ?_, fun i => i * (g.coeff 0 / g.coeff r), by simp, fun i hi => ?_,
    fun i hi => ?_⟩
  · have hper := val_sub hr0 hs g r
    rw [sub_self] at hper
    rcases lt_or_ge 0 (val r s 0 g) with h | h
    · refine ⟨-1, 1, Or.inl rfl, fun i hi hir => ?_, ?_⟩
      · rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
        · subst h1; simpa using h
        · rw [one_mul]; exact pj s _ (by omega) (by omega)
      · rw [one_mul]; exact (pj s _ (by omega) (by omega)).le
    · refine ⟨0, 1, Or.inl rfl, fun i hi hir => ?_, ?_⟩
      · simpa using pj s i hi hir
      · simp only [zero_add, one_mul]
        by_contra hc
        push Not at hc
        nlinarith
  · push_cast
    have := div_pos p0 pr
    linarith
  · obtain rfl : i = 0 := by omega
    refine ⟨?_, fun j hj hjr => ?_⟩
    · rw [e0]; field_simp; simp
    · rw [ej _ j hj hjr]; simpa using hg.2 j (by omega)

theorem bitlike_of_roots {Q : ℝ[X]} {M : ℕ} (hd : Q.natDegree ≤ M) (hc : 0 ≤ Q.coeff M)
    {u : ℕ → ℝ} (hu : ∀ i j, i < j → j < M → u i < u j) (hu0 : ∀ i < M, 0 ≤ u i)
    (hz : ∀ i < M, Q.eval (-u i) = 0) : Bitlike M Q := by
  rw [factor hd hu hz]
  exact Bitlike.of_prod hc hu0

/-- The last factor may be arbitrary. -/
theorem Inv.final {r m : ℕ} (hr : 2 ≤ r) {p F : ℝ[X]} (hF : Inv r (m + 1) F)
    (hp : PosCoeff r 1 p) {j : ℕ} (hj : j < r) :
    Bitlike (if j = 0 then m + 2 else m + 1) (sec r (p * F) j) := by
  have hr0 : 0 < r := by omega
  have hp1 : p.natDegree ≤ r := by simpa using hp.1
  obtain ⟨x, h0, hx, hz⟩ := hF.roots
  split_ifs with hj0
  · subst hj0
    obtain ⟨y, hy0, hy, hyz, -, -⟩ := Inv.step_zero hr hF.pos hp h0 hx hz
    have hs := (hp.mul hF.pos).sec_zero hr0
    exact bitlike_of_roots (u := fun i => y (i + 1)) hs.1 (hs.2 _ le_rfl).le
      (fun i k hik hk => lt_of_steps hy (by omega) (by omega))
      (fun i hi => (hy0 ▸ lt_of_steps hy (Nat.succ_pos i) (by omega)).le)
      (fun i hi => by rw [← val_zero_eq hr0]; exact hyz i hi)
  · have hj1 : 0 < j := by omega
    have hs := (hp.mul hF.pos).sec_pos hj1 hj
    have cont : ∀ G : ℝ[X], Continuous fun s : ℝ => G.eval (-s) := fun G =>
      G.continuous.comp continuous_neg
    -- zeros of the old section
    obtain ⟨v, hv⟩ := alt_roots (x := fun i => x (i + 1)) (M := m) (cont (sec r F j))
      (fun i hi => hx (i + 1) (by omega)) fun i hi => by
        rw [← val_eq_eval hr0 _ hj]
        exact (hz i (by omega)).2 j hj1 hj
    let z : ℕ → ℝ := fun i => if i = 0 then 0 else v (i - 1)
    have hzstep : ∀ i < m, z i < z (i + 1) := fun i hi => by
      simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      split_ifs with h
      · subst h
        exact (h0 ▸ lt_of_steps hx one_pos (by omega) : 0 < x 1).trans (hv 0 hi).1
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact (hv i (by omega)).2.1.trans (hv (i + 1) hi).1
    obtain ⟨b, hb, hbs⟩ := exists_large hs.1 (hs.2 _ le_rfl) (z m)
    let z' : ℕ → ℝ := fun i => if i ≤ m then z i else b
    have hz' : ∀ i < m + 1, z' i < z' (i + 1) := fun i hi => by
      simp only [z']
      rw [ite_eq_left (by omega)]
      split_ifs with h
      · exact hzstep i (by omega)
      · obtain rfl : i = m := by omega
        exact hb
    obtain ⟨u, hu⟩ := alt_roots (cont (sec r (p * F) j)) hz' fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have := hs.2 0 (by omega)
        simp only [z', z, Nat.zero_le, ite_true]
        simpa [coeff_zero_eq_eval_zero] using this
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        simp only [z']
        split_ifs with h
        · simp only [z, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
            Nat.add_sub_cancel]
          obtain ⟨hv1, hv2, hv3⟩ := hv i (by omega)
          have hpos : 0 < v i := (h0 ▸ lt_of_steps hx (Nat.succ_pos i) (by omega)).trans hv1
          rw [← val_eq_eval hr0 _ hj] at hv3
          rw [← val_eq_eval hr0 _ hj, val_mul _ _ hp1]
          have hA := sign_between hr0 hF.pos hx (fun i hi => (hz i hi).1)
            (show i + 1 ≤ m + 1 by omega) hv1 (fun _ => hv2)
          refine conv_mid hr (fun k hk => hp.2 k (by simpa using hk)) hv3 ?_ fun k hk hkr => ?_
          · rw [val_sub hr0 hpos, hv3, mul_zero]
          · have h2 := (hF.one _ hpos).before_zero hr hpos (val_sub hr0 hpos F) hv3
              (i := k) (k := j) (by omega) (by omega) (by omega) (by omega)
            rw [sub_self] at h2
            have h4 := mul_pos hA h2
            set A := val r (v i) 0 F
            refine pos_aux (a := A * A) ?_ (mul_self_nonneg A)
            linarith
        · obtain rfl : i = m := by omega
          exact hbs
    have hz0 : ∀ i ≤ m, 0 ≤ z' i := fun i hi => by
      have : z' 0 = 0 := by simp [z', z]
      exact this ▸ le_of_steps hz' (Nat.zero_le i) (by omega)
    refine bitlike_of_roots (u := u) hs.1 (hs.2 _ le_rfl).le (fun i k hik hk => ?_)
      (fun i hi => (hz0 i (by omega)).trans (hu i hi).1.le) (fun i hi => (hu i hi).2.2)
    exact ((hu i (by omega)).2.1.trans_le (le_of_steps hz' (by omega) (by omega))).trans
      (hu k hk).1

end CarryBits
