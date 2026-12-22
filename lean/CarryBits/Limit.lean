import CarryBits.Roots

/-!
# Theorem 2.1: the general case, by approximation
-/

open Finset Polynomial Filter Topology

namespace CarryBits

/-- Coefficientwise convergence. -/
def CTendsto (Q : ℕ → ℝ[X]) (R : ℝ[X]) : Prop :=
  ∀ k, Tendsto (fun n => (Q n).coeff k) atTop (𝓝 (R.coeff k))

theorem CTendsto.mul {Q Q' : ℕ → ℝ[X]} {R R' : ℝ[X]} (h : CTendsto Q R) (h' : CTendsto Q' R') :
    CTendsto (fun n => Q n * Q' n) (R * R') := fun k => by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (h x.1).mul (h' x.2)

theorem CTendsto.prod {ι : Type*} (T : Finset ι) {Q : ι → ℕ → ℝ[X]} {R : ι → ℝ[X]}
    (h : ∀ i ∈ T, CTendsto (Q i) (R i)) : CTendsto (fun n => ∏ i ∈ T, Q i n) (∏ i ∈ T, R i) := by
  classical
  induction T using Finset.induction_on with
  | empty => intro k; simp only [prod_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The polynomial with coefficients `c 0, …, c r`. -/
noncomputable def ofCoeff (r : ℕ) (c : ℕ → ℝ) : ℝ[X] := ∑ k ∈ range (r + 1), monomial k (c k)

theorem coeff_ofCoeff (r : ℕ) (c : ℕ → ℝ) (k : ℕ) :
    (ofCoeff r c).coeff k = if k ≤ r then c k else 0 := by
  rw [ofCoeff, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [sum_ite_eq' (range (r + 1)) k]
  simp only [mem_range, Nat.lt_succ_iff]

theorem natDegree_ofCoeff_le (r : ℕ) (c : ℕ → ℝ) : (ofCoeff r c).natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [coeff_ofCoeff, ite_eq_right (by omega)]

theorem PosCoeff.ofCoeff {r : ℕ} {c : ℕ → ℝ} (hc : ∀ k ≤ r, 0 < c k) :
    PosCoeff r 1 (ofCoeff r c) := by
  refine ⟨by simpa using natDegree_ofCoeff_le r c, fun k hk => ?_⟩
  rw [one_mul] at hk
  rw [coeff_ofCoeff, ite_eq_left hk]
  exact hc k hk

theorem exists_pos_approx {r : ℕ} {g : ℝ[X]} (hd : g.natDegree ≤ r) (hg : ∀ k, 0 ≤ g.coeff k) :
    ∃ Q : ℕ → ℝ[X], (∀ n, PosCoeff r 1 (Q n)) ∧ CTendsto Q g := by
  refine ⟨fun n => ofCoeff r fun k => g.coeff k + 1 / ((n : ℝ) + 1),
    fun n => PosCoeff.ofCoeff fun k _ => add_pos_of_nonneg_of_pos (hg k) (by positivity),
    fun k => ?_⟩
  simp only [coeff_ofCoeff]
  split_ifs with h
  · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact tendsto_const_nhds

/-- Log-concave polynomials of degree at most `r`, as in Section 2. -/
structure LCPoly (r : ℕ) (p : ℝ[X]) : Prop where
  deg : p.natDegree ≤ r
  nonneg : ∀ k, 0 ≤ p.coeff k
  interval : ∀ a b c, a ≤ b → b ≤ c → p.coeff a ≠ 0 → p.coeff c ≠ 0 → p.coeff b ≠ 0
  lc : ∀ k, p.coeff k * p.coeff (k + 2) ≤ p.coeff (k + 1) ^ 2
  ne : p ≠ 0

/-- Extend a positive sequence on `[u, v]` by geometric tails with ratio `ε`. -/
noncomputable def ext (u v : ℕ) (c : ℕ → ℝ) (ε : ℝ) (k : ℕ) : ℝ :=
  if k < u then ε ^ (u - k) * c u else if v < k then ε ^ (k - v) * c v else c k

theorem ext_lc {u v : ℕ} (huv : u ≤ v) {c : ℕ → ℝ} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hc : ∀ k, u ≤ k → k ≤ v → 0 < c k) (hlc : ∀ k, c k * c (k + 2) ≤ c (k + 1) ^ 2)
    (hε : ∀ a b, u ≤ a → a ≤ v → u ≤ b → b ≤ v → ε * c a ≤ c b) (k : ℕ) :
    ext u v c ε k * ext u v c ε (k + 2) ≤ ext u v c ε (k + 1) ^ 2 := by
  have lo : ∀ k d, u = k + d → 0 < d → ext u v c ε k = ε ^ d * c u := fun k d h hd => by
    rw [ext, ite_eq_left (by omega), show u - k = d by omega]
  have hi : ∀ k d, k = v + d → 0 < d → ext u v c ε k = ε ^ d * c v := fun k d h hd => by
    rw [ext, ite_eq_right (by omega), ite_eq_left (by omega), show k - v = d by omega]
  have mid : ∀ k, u ≤ k → k ≤ v → ext u v c ε k = c k := fun k h h' => by
    rw [ext, ite_eq_right (by omega), ite_eq_right (by omega)]
  have cu := hc u le_rfl huv
  have cv := hc v huv le_rfl
  rcases Nat.lt_or_ge k u with hk | hk
  · obtain ⟨d, hd⟩ : ∃ d, u = k + 1 + d := ⟨u - (k + 1), by omega⟩
    rcases d with _ | _ | d
    · -- `k + 1 = u`
      rw [lo k 1 (by omega) one_pos, mid (k + 1) (by omega) (by omega), show k + 1 = u by omega,
        show k + 2 = u + 1 by omega]
      rcases Nat.lt_or_ge u v with h | h
      · rw [mid (u + 1) (by omega) (by omega)]
        have := mul_le_mul_of_nonneg_right (hε (u + 1) u (by omega) (by omega) le_rfl huv) cu.le
        nlinarith
      · obtain rfl : u = v := by omega
        rw [hi (u + 1) 1 (by omega) one_pos]
        have : ε * ε ≤ 1 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_pos cu cu).le]
    · -- `k + 2 = u`
      rw [lo k 2 (by omega) two_pos, lo (k + 1) 1 (by omega) one_pos,
        mid (k + 2) (by omega) (by omega), show k + 2 = u by omega]
      exact le_of_eq (by ring)
    · rw [lo k (d + 3) (by omega) (by omega), lo (k + 1) (d + 2) (by omega) (by omega),
        lo (k + 2) (d + 1) (by omega) (by omega)]
      exact le_of_eq (by ring)
  · rcases Nat.lt_or_ge v (k + 2) with hk2 | hk2
    · rcases Nat.lt_or_ge v (k + 1) with hk1 | hk1
      · rcases Nat.lt_or_ge v k with hk0 | hk0
        · obtain ⟨d, rfl⟩ : ∃ d, k = v + (d + 1) := ⟨k - v - 1, by omega⟩
          rw [hi _ (d + 1) rfl (by omega), hi (v + (d + 1) + 1) (d + 2) (by omega) (by omega),
            hi (v + (d + 1) + 2) (d + 3) (by omega) (by omega)]
          exact le_of_eq (by ring)
        · obtain rfl : k = v := by omega
          rw [mid k hk le_rfl, hi _ 1 rfl one_pos, hi _ 2 rfl two_pos]
          exact le_of_eq (by ring)
      · -- `k + 1 = v`
        rw [mid k hk (by omega), mid (k + 1) (by omega) (by omega),
          hi (k + 2) 1 (by omega) one_pos, show v = k + 1 by omega]
        have h3 := hε k (k + 1) hk (by omega) (by omega) (by omega)
        have h4 := hc (k + 1) (by omega) (by omega)
        have := mul_le_mul_of_nonneg_right h3 h4.le
        nlinarith
    · rw [mid k hk (by omega), mid (k + 1) (by omega) (by omega), mid (k + 2) (by omega) hk2]
      exact hlc k

theorem LCPoly.exists_approx {r : ℕ} {p : ℝ[X]} (hp : LCPoly r p) :
    ∃ Q : ℕ → ℝ[X], (∀ n, PosCoeff r 1 (Q n)) ∧ (∀ n k, k + 2 ≤ r →
      (Q n).coeff k * (Q n).coeff (k + 2) ≤ (Q n).coeff (k + 1) ^ 2) ∧ CTendsto Q p := by
  set u := p.natTrailingDegree with hu
  set v := p.natDegree with hv
  have huv : u ≤ v := natTrailingDegree_le_natDegree p
  have hcu : p.coeff u ≠ 0 := by
    have := trailingCoeff_ne_zero.2 hp.ne
    exact this
  have hcv : p.coeff v ≠ 0 := by
    have := leadingCoeff_ne_zero.2 hp.ne
    exact this
  have hpos : ∀ k, u ≤ k → k ≤ v → 0 < p.coeff k := fun k h1 h2 =>
    lt_of_le_of_ne (hp.nonneg k) (hp.interval u k v h1 h2 hcu hcv).symm
  have hne : (Icc u v).Nonempty := ⟨u, mem_Icc.2 ⟨le_rfl, huv⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image (Icc u v) p.coeff hne
  obtain ⟨l, hl, hmax⟩ := exists_max_image (Icc u v) p.coeff hne
  have hi0 := hpos i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
  have hl0 := hpos l (mem_Icc.1 hl).1 (mem_Icc.1 hl).2
  set δ := p.coeff i / p.coeff l with hδ
  have hδ0 : 0 < δ := div_pos hi0 hl0
  have hδ1 : δ ≤ 1 := (div_le_one hl0).2 (hmin l hl)
  let e : ℕ → ℝ := fun n => δ * (1 / ((n : ℝ) + 1))
  have he0 : ∀ n, 0 < e n := fun n => mul_pos hδ0 (by positivity)
  have hen : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have heδ : ∀ n, e n ≤ δ := fun n => mul_le_of_le_one_right hδ0.le (hen n)
  have helim : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rwa [mul_zero] at this
  have hε : ∀ n a b, u ≤ a → a ≤ v → u ≤ b → b ≤ v → e n * p.coeff a ≤ p.coeff b := by
    intro n a b h1 h2 h3 h4
    calc e n * p.coeff a ≤ δ * p.coeff l :=
          mul_le_mul (heδ n) (hmax a (mem_Icc.2 ⟨h1, h2⟩)) (hp.nonneg a) hδ0.le
      _ = p.coeff i := div_mul_cancel₀ _ hl0.ne'
      _ ≤ p.coeff b := hmin b (mem_Icc.2 ⟨h3, h4⟩)
  refine ⟨fun n => ofCoeff r (ext u v p.coeff (e n)), fun n => PosCoeff.ofCoeff fun k _ => ?_,
    fun n k hk => ?_, fun k => ?_⟩
  · rw [ext]
    split_ifs with h1 h2
    · exact mul_pos (pow_pos (he0 n) _) (hpos u le_rfl huv)
    · exact mul_pos (pow_pos (he0 n) _) (hpos v huv le_rfl)
    · exact hpos k (by omega) (by omega)
  · rw [coeff_ofCoeff, coeff_ofCoeff, coeff_ofCoeff, ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ext_lc huv (he0 n) ((heδ n).trans hδ1) hpos hp.lc (hε n) k
  · simp only [coeff_ofCoeff]
    have pw : ∀ d : ℕ, 0 < d → ∀ x : ℝ, Tendsto (fun n => e n ^ d * x) atTop (𝓝 0) :=
      fun d hd x => by simpa [hd.ne'] using (helim.pow d).mul_const x
    split_ifs with h
    · simp only [ext]
      split_ifs with h1 h2
      · rw [coeff_eq_zero_of_lt_natTrailingDegree h1]
        exact pw _ (by omega) _
      · rw [coeff_eq_zero_of_natDegree_lt h2]
        exact pw _ (by omega) _
      · exact tendsto_const_nhds
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hp.deg; omega)]
      exact tendsto_const_nhds

/-- Step 1 for positive factors. -/
theorem inv_prod {ι : Type*} {r : ℕ} (hr : 2 ≤ r) (T : Finset ι) {p : ι → ℝ[X]}
    (hp : ∀ i ∈ T, PosCoeff r 1 (p i))
    (hlc : ∀ i ∈ T, ∀ k, k + 2 ≤ r → (p i).coeff k * (p i).coeff (k + 2) ≤ (p i).coeff (k + 1) ^ 2)
    {g : ℝ[X]} (hg : PosCoeff r 1 g) : Inv r (T.card + 1) ((∏ i ∈ T, p i) * g) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Inv.base hr hg
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, mul_assoc]
    exact (ih (fun i hi => hp i (mem_insert_of_mem hi))
      fun i hi => hlc i (mem_insert_of_mem hi)).step hr (hp a (mem_insert_self a s))
        (hlc a (mem_insert_self a s))

/-- Theorem 2.1 with exactly two arbitrary factors `g` and `f`. -/
theorem bitlike_two {ι : Type*} {r : ℕ} (hr : 2 ≤ r) (T : Finset ι) {p : ι → ℝ[X]}
    (hp : ∀ i ∈ T, LCPoly r (p i)) {f g : ℝ[X]} (hfd : f.natDegree ≤ r)
    (hf : ∀ k, 0 ≤ f.coeff k) (hgd : g.natDegree ≤ r) (hg : ∀ k, 0 ≤ g.coeff k) {j : ℕ}
    (hj : j < r) : Bitlike (if j = 0 then T.card + 2 else T.card + 1)
      (sec r (f * ((∏ i ∈ T, p i) * g)) j) := by
  classical
  obtain ⟨f', hf1, hf2⟩ := exists_pos_approx hfd hf
  obtain ⟨g', hg1, hg2⟩ := exists_pos_approx hgd hg
  have : ∀ i, ∃ Q : ℕ → ℝ[X], i ∈ T → (∀ n, PosCoeff r 1 (Q n)) ∧ (∀ n k, k + 2 ≤ r →
      (Q n).coeff k * (Q n).coeff (k + 2) ≤ (Q n).coeff (k + 1) ^ 2) ∧ CTendsto Q (p i) := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨Q, hQ⟩ := (hp i hi).exists_approx
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose P hP using this
  refine Bitlike.of_tendsto (Q := fun n => sec r (f' n * ((∏ i ∈ T, P i n) * g' n)) j)
    (fun n => (inv_prod hr T (fun i hi => (hP i hi).1 n) (fun i hi => (hP i hi).2.1 n)
      (hg1 n)).final hr (hf1 n) hj) fun k => ?_
  simp only [coeff_sec (show 0 < r by omega)]
  exact (hf2.mul ((CTendsto.prod T fun i hi => (hP i hi).2.2).mul hg2)) _

theorem bitlike_one {r : ℕ} (hr : 2 ≤ r) {g : ℝ[X]} (hgd : g.natDegree ≤ r)
    (hg : ∀ k, 0 ≤ g.coeff k) {j : ℕ} (hj : j < r) :
    Bitlike (if j = 0 then 1 else 0) (sec r g j) := by
  have hr0 : 0 < r := by omega
  split_ifs with h
  · subst h
    have e : sec r g 0 = (C (g.coeff 0) + C (g.coeff r) * X) * C 1 := by
      ext k
      rw [coeff_sec hr0, C_1, mul_one, coeff_add, coeff_C, coeff_C_mul, coeff_X]
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by nlinarith)]; simp
    rw [e]
    exact (Bitlike.const zero_le_one).linear_mul (hg 0) (hg r)
  · have e : sec r g j = C (g.coeff j) := by
      ext k
      rw [coeff_sec hr0, coeff_C]
      rcases k with _ | k
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by
          have : r * 1 ≤ r * (k + 1) := Nat.mul_le_mul_left r (by omega)
          omega)]
        simp
    rw [e]
    exact Bitlike.const (hg j)

theorem sec_endpoints {ι : Type*} {r : ℕ} (hr : 0 < r) (U : Finset ι) (α β : ι → ℝ)
    (F : ℝ[X]) {j : ℕ} (hj : j < r) :
    sec r ((∏ i ∈ U, (C (α i) + C (β i) * X ^ r)) * F) j =
      (∏ i ∈ U, (C (α i) + C (β i) * X)) * sec r F j := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_assoc, sec_endpoint hr _ _ _ hj, ih, mul_assoc]

theorem bitlike_endpoints {ι : Type*} (U : Finset ι) {α β : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hβ : ∀ i, 0 ≤ β i) {Q : ℝ[X]} {m : ℕ} (hQ : Bitlike m Q) :
    Bitlike (m + U.card) ((∏ i ∈ U, (C (α i) + C (β i) * X)) * Q) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using hQ
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, mul_assoc, ← add_assoc]
    exact ih.linear_mul (hα a) (hβ a)

/-- **Theorem 2.1** for `n` factors, with the number of bits. -/
theorem bitlike_sec {n r : ℕ} (hr : 2 ≤ r) {P : Fin n → ℝ[X]} (hd : ∀ i, (P i).natDegree ≤ r)
    (hn : ∀ i k, 0 ≤ (P i).coeff k) {E : Finset (Fin n)} (hE : E.card ≤ 2)
    (h : ∀ i ∉ E, LCPoly r (P i) ∨
      P i = C ((P i).coeff 0) + C ((P i).coeff r) * X ^ r) {j : ℕ} (hj : j < r) :
    Bitlike (if j = 0 then n else n - 1) (sec r (∏ i, P i) j) := by
  classical
  have hr0 : 0 < r := by omega
  set U : Finset (Fin n) := univ.filter fun i =>
    i ∉ E ∧ P i = C ((P i).coeff 0) + C ((P i).coeff r) * X ^ r with hU
  set W := univ \ U with hW
  have hEW : E ⊆ W := fun i hi => by simp [hW, hU, hi]
  have hWL : ∀ i ∈ W, i ∉ E → LCPoly r (P i) := fun i hi hiE => by
    refine (h i hiE).resolve_right fun h' => ?_
    rw [hW, Finset.mem_sdiff] at hi
    exact hi.2 (by rw [hU]; exact mem_filter.2 ⟨mem_univ i, hiE, h'⟩)
  have hcard : W.card + U.card = n := by
    have := card_sdiff_add_card_eq_card (subset_univ U)
    simpa using this
  have hprod : ∏ i, P i =
      (∏ i ∈ U, (C ((P i).coeff 0) + C ((P i).coeff r) * X ^ r)) * ∏ i ∈ W, P i := by
    rw [← prod_sdiff (subset_univ U), mul_comm]
    congr 1
    exact prod_congr rfl fun i hi => (mem_filter.1 hi).2.2
  rw [hprod, sec_endpoints hr0 U _ _ _ hj]
  -- the factors that are not endpoint factors
  rcases Nat.eq_zero_or_pos W.card with h1 | h1
  · rw [card_eq_zero.1 h1, prod_empty]
    split_ifs with hj0
    · subst hj0
      have : sec r (1 : ℝ[X]) 0 = C 1 := by
        ext k
        rw [coeff_sec hr0, coeff_one, coeff_C]
        simp [hr0.ne']
      rw [this]
      exact (bitlike_endpoints U (fun i => hn i 0) (fun i => hn i r)
        (Bitlike.const zero_le_one)).mono (by omega)
    · have : sec r (1 : ℝ[X]) j = 0 := by
        ext k
        rw [coeff_sec hr0, coeff_one, ite_eq_right (by omega), coeff_zero]
      rw [this, mul_zero]; exact Bitlike.zero _
  have key : Bitlike (if j = 0 then W.card else W.card - 1) (sec r (∏ i ∈ W, P i) j) := by
    rcases Nat.lt_or_ge W.card 2 with h2 | h2
    · obtain ⟨a, ha⟩ := card_eq_one.1 (show W.card = 1 by omega)
      rw [ha, prod_singleton, card_singleton]
      exact bitlike_one hr (hd a) (hn a) hj
    · obtain ⟨E', h1, h3, h4⟩ := exists_subsuperset_card_eq hEW hE h2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h4
      have e : ∏ i ∈ W, P i = P a * ((∏ i ∈ W \ {a, b}, P i) * P b) := by
        rw [← prod_sdiff h3, prod_pair hab]; ring
      have hc : (W \ {a, b}).card = W.card - 2 := by rw [card_sdiff_of_subset h3, h4]
      have := bitlike_two hr (W \ {a, b}) (p := P) (fun i hi => hWL i (Finset.mem_sdiff.1 hi).1
        fun hiE => (Finset.mem_sdiff.1 hi).2 (h1 hiE)) (hd a) (hn a) (hd b) (hn b) hj
      rw [e]
      refine this.mono ?_
      rw [hc]
      split_ifs <;> omega
  refine (bitlike_endpoints U (fun i => hn i 0) (fun i => hn i r) key).mono ?_
  split_ifs <;> omega

end CarryBits
