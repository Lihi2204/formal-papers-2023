module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.VardiWolperAutomaton
public import Papers.arxiv_2306_05806.BSCCMeasureTools

/-!
# Perron–Frobenius SCC Classification for the Vardi–Wolper Product

This module classifies the strongly connected components of the separated Vardi–Wolper product
matrix `vwProdMat` into accepting recurrent SCCs (`vwVRec`), zero-probability states (`vwVZero`),
and transient states (`vwVUnknown`), proves exact probability characterization on every class
(via Doob `h`-transforms and the BSCC 0–1 law), and constructs an invertible `(N + 1) × (N + 1)`
integer linear system `vwIntSysMat` whose Cramer ratio recovers the exact `PCTL*(◇,□)` path
satisfaction probability `M.prob s_init {π | Φ.Sat M π}`.

## Main definitions

* `vwStep`, `vwReach`, `vwSCC`, `vwIsSingular`: product graph SCCs and Perron-root-`1` test.
* `vwVRec`, `vwVZero`, `vwVUnknown`: three-way partition of the product state space.
## Main results

* `vwIsSingular_iff_hasAccess_perronRoot_one`: Perron-root-`1` characterization of singular SCCs.
* `vwIsSingular_iff_int_padSubmatrix_det_zero`: exact integer determinant test for `vwIsSingular`.
* `vwProbVec_singular_invariance`, `vwProbVec_eq_zero_of_singular_not_acc`,
  `vwProbVec_pos_of_mem_vRec`, `vwVRec_proj_bscc_and_sum_eq_one`, `vwProbVec_eq_zero_of_mem_vZero`.
-/

public section

namespace Papers.arxiv_2306_05806

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

/-! ### Product Graph SCCs and Three-Way Partition -/

/-- One-step positive-weight edge relation of a real matrix `P`. -/
@[expose] def vwStep {ι : Type*} (P : Matrix ι ι ℝ) (u v : ι) : Prop :=
  0 < P u v

theorem vwStep_iff {ι : Type*} (P : Matrix ι ι ℝ) (u v : ι) : vwStep P u v ↔ 0 < P u v := Iff.rfl

/-- Reflexive-transitive reachability in the positive-weight graph of `P`. -/
@[expose] def vwReach {ι : Type*} (P : Matrix ι ι ℝ) (u v : ι) : Prop :=
  Relation.ReflTransGen (vwStep P) u v

theorem vwReach_iff {ι : Type*} (P : Matrix ι ι ℝ) (u v : ι) :
    vwReach P u v ↔ Relation.ReflTransGen (vwStep P) u v := Iff.rfl

/-- Strongly connected component of `u` in the positive-weight graph of `P`. -/
@[expose] def vwSCC {ι : Type*} (P : Matrix ι ι ℝ) (u : ι) : Set ι :=
  {v | vwReach P u v ∧ vwReach P v u}

theorem mem_vwSCC_iff {ι : Type*} (P : Matrix ι ι ℝ) (u v : ι) :
    v ∈ vwSCC P u ↔ vwReach P u v ∧ vwReach P v u := Iff.rfl

/-- Whether `u`'s SCC has `det(I - P_C) = 0` (equivalently, `P_C` is irreducible with
`perronRoot = 1`). -/
@[expose] def vwIsSingular {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (u : ι) :
    Prop :=
  (@padSubmatrix ι ℝ _ _ _ (fun v => v ∈ vwSCC P u) (Classical.decPred _) (1 - P)).det = 0

/-- Accepting singular SCCs (`V_rec`). -/
@[expose] def vwVRec {n k : ℕ} (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (nodes : List StarDAGNode) : Set (Fin n × (Fin k → Bool)) :=
  {u | vwIsSingular P u ∧ vwAccSet nodes k (vwSCC P u)}

theorem mem_vwVRec_iff {n k : ℕ} (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (nodes : List StarDAGNode) (u : Fin n × (Fin k → Bool)) :
    u ∈ vwVRec P nodes ↔ vwIsSingular P u ∧ vwAccSet nodes k (vwSCC P u) := Iff.rfl

/-- Zero-probability states (`V_0`): non-accepting singular SCCs and states unable to reach `V_rec`.
-/
@[expose] def vwVZero {n k : ℕ} (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (nodes : List StarDAGNode) : Set (Fin n × (Fin k → Bool)) :=
  {u | u ∉ vwVRec P nodes ∧ (vwIsSingular P u ∨ ¬ ∃ v ∈ vwVRec P nodes, vwReach P u v)}

theorem mem_vwVZero_iff {n k : ℕ} (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (nodes : List StarDAGNode) (u : Fin n × (Fin k → Bool)) :
    u ∈ vwVZero P nodes ↔
      u ∉ vwVRec P nodes ∧ (vwIsSingular P u ∨ ¬ ∃ v ∈ vwVRec P nodes, vwReach P u v) := Iff.rfl

/-- Remaining transient states (`V_?`). -/
@[expose] def vwVUnknown {n k : ℕ} (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (nodes : List StarDAGNode) : Set (Fin n × (Fin k → Bool)) :=
  {u | u ∉ vwVRec P nodes ∧ u ∉ vwVZero P nodes}

/-- Minimum packed index representative of `u`'s SCC. -/
@[expose] def vwIsSCCMin {n k : ℕ}
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (u : Fin (n * 2 ^ k)) : Prop :=
  ∀ v : Fin (n * 2 ^ k), vwEquiv n k v ∈ vwSCC P (vwEquiv n k u) → u.1 ≤ v.1

theorem vwIsSCCMin_iff {n k : ℕ}
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (u : Fin (n * 2 ^ k)) :
    vwIsSCCMin P u ↔ ∀ v : Fin (n * 2 ^ k), vwEquiv n k v ∈ vwSCC P (vwEquiv n k u) → u.1 ≤ v.1 :=
  Iff.rfl

theorem vwSCC_self {ι : Type*} (P : Matrix ι ι ℝ) (u : ι) : u ∈ vwSCC P u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

theorem vwSCC_eq_of_mem {ι : Type*} {P : Matrix ι ι ℝ} {u v : ι} (h : v ∈ vwSCC P u) :
    vwSCC P v = vwSCC P u := by
  ext w
  exact ⟨fun ⟨hvw, hwv⟩ => ⟨h.1.trans hvw, hwv.trans h.2⟩,
    fun ⟨huw, hwu⟩ => ⟨h.2.trans huw, hwu.trans h.1⟩⟩

theorem vwIsSingular_of_mem_vwSCC {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    {u v : ι} (h : v ∈ vwSCC P u) : vwIsSingular P v ↔ vwIsSingular P u := by
  simp only [vwIsSingular]
  rw [vwSCC_eq_of_mem h]

theorem vwReach_iff_eq_or_hasAccess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ∀ a b, 0 ≤ P a b) (u v : ι) :
    vwReach P u v ↔ u = v ∨ Matrix.HasAccess P u v := by
  have hpow_pos : ∀ {a b : ι} {m : ℕ}, 1 ≤ m → 0 < (P ^ m) a b → vwReach P a b := by
    intro a b m hm
    induction m generalizing a with
    | zero => omega
    | succ m ih =>
      intro hpos
      cases m with
      | zero =>
        rw [pow_one] at hpos
        exact Relation.ReflTransGen.single hpos
      | succ m =>
        rw [pow_succ', Matrix.mul_apply] at hpos
        have hex : ∃ w : ι, 0 < P a w * (P ^ (m + 1)) w b := by
          by_contra hno
          push Not at hno
          have hle : ∑ w : ι, P a w * (P ^ (m + 1)) w b ≤ 0 :=
            Finset.sum_nonpos fun w _ => hno w
          linarith
        obtain ⟨w, hw⟩ := hex
        have hPnn : 0 ≤ P a w := hP a w
        have hMnn : 0 ≤ (P ^ (m + 1)) w b := by
          clear hw hpos ih hPnn
          induction (m + 1) generalizing w with
          | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
          | succ r ihr =>
            rw [pow_succ', Matrix.mul_apply]
            exact Finset.sum_nonneg fun t _ => mul_nonneg (hP w t) (ihr t)
        have h1 : 0 < P a w := by
          by_contra h0
          have : P a w = 0 := le_antisymm (not_lt.mp h0) hPnn
          rw [this, zero_mul] at hw
          exact lt_irrefl 0 hw
        have h2 : 0 < (P ^ (m + 1)) w b := by
          by_contra h0
          have : (P ^ (m + 1)) w b = 0 := le_antisymm (not_lt.mp h0) hMnn
          rw [this, mul_zero] at hw
          exact lt_irrefl 0 hw
        exact Relation.ReflTransGen.head h1 (ih (by omega) h2)
  constructor
  · intro hr
    induction hr with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      right
      rcases ih with rfl | hab
      · exact Matrix.hasAccess_of_pos hbc
      · exact hab.trans hP (Matrix.hasAccess_of_pos hbc)
  · rintro (rfl | hacc)
    · exact Relation.ReflTransGen.refl
    · obtain ⟨m, hm1, hmpos⟩ := (Matrix.hasAccess_def P u v).mp hacc
      exact hpow_pos hm1 hmpos

private lemma vwSCC_eq_communicatingClass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ∀ a b, 0 ≤ P a b) {u : ι} (hacc : Matrix.HasAccess P u u) :
    vwSCC P u = P.communicatingClass u := by
  ext v
  simp only [vwSCC, Set.mem_ofPred_eq, Matrix.mem_communicatingClass_iff,
    Matrix.communicates_def, vwReach_iff_eq_or_hasAccess hP]
  constructor
  · rintro ⟨rfl | h1, h2 | h2⟩
    · exact ⟨hacc, hacc⟩
    · exact ⟨hacc, hacc⟩
    · subst h2; exact ⟨hacc, hacc⟩
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, Or.inr h2⟩

/-- `vwIsSingular P u` holds iff `u` lies on a positive cycle and its SCC is a communicating class
with Perron root `1` (provided every irreducible submatrix has Perron root `≤ 1`). -/
theorem vwIsSingular_iff_hasAccess_perronRoot_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ∀ a b, 0 ≤ P a b)
    (hperron_le : ∀ (C : Set ι) [Fintype C] [Nonempty C], (P.submatrixClass C).IsIrreducible →
      (P.submatrixClass C).perronRoot ≤ 1)
    (u : ι) :
    vwIsSingular P u ↔
      Matrix.HasAccess P u u ∧
        @Matrix.perronRoot (vwSCC P u)
          (@Subtype.fintype ι (· ∈ vwSCC P u) (Classical.decPred _) _)
          (P.submatrixClass (vwSCC P u)) = 1 := by
  classical
  have hsub_eq : (1 - P).submatrixClass (vwSCC P u) = 1 - P.submatrixClass (vwSCC P u) := by
    ext ⟨a, _⟩ ⟨b, _⟩
    simp [Matrix.submatrixClass_apply, Matrix.one_apply, Subtype.ext_iff]
  have hdet_eq :
      (@padSubmatrix ι ℝ _ _ _ (fun v => v ∈ vwSCC P u) (Classical.decPred _) (1 - P)).det =
      (1 - P.submatrixClass (vwSCC P u)).det := by
    rw [det_padSubmatrix]
    exact congrArg Matrix.det hsub_eq
  by_cases hacc : Matrix.HasAccess P u u
  · have hcc_eq : vwSCC P u = P.communicatingClass u := vwSCC_eq_communicatingClass hP hacc
    have hcomm : Matrix.IsCommunicatingClass P (vwSCC P u) := by
      rw [hcc_eq]
      exact Matrix.isCommunicatingClass_communicatingClass hP hacc
    have hirr : (P.submatrixClass (vwSCC P u)).IsIrreducible :=
      Matrix.isIrreducible_submatrixClass hP hcomm
    have hne : Nonempty (vwSCC P u) := ⟨⟨u, vwSCC_self P u⟩⟩
    have hle : (P.submatrixClass (vwSCC P u)).perronRoot ≤ 1 := hperron_le (vwSCC P u) hirr
    simp only [vwIsSingular, hdet_eq, hacc, true_and]
    exact (perronRoot_eq_one_iff_det_one_sub_eq_zero hirr hle).symm
  · have hsing : vwSCC P u = {u} := by
      ext v
      simp only [vwSCC, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        vwReach_iff_eq_or_hasAccess hP]
      constructor
      · rintro ⟨rfl | h1, h2 | h2⟩
        · rfl
        · rfl
        · exact h2
        · exact False.elim (hacc (h1.trans hP h2))
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hPuu : P u u = 0 := by
      by_contra hne
      have hpos : 0 < P u u := lt_of_le_of_ne (hP u u) (Ne.symm hne)
      exact hacc (Matrix.hasAccess_of_pos hpos)
    have hsub1 : (1 - P.submatrixClass (vwSCC P u)) = 1 := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      rw [hsing, Set.mem_singleton_iff] at ha hb
      subst ha; subst hb
      simp [Matrix.submatrixClass_apply, hPuu]
    simp only [vwIsSingular, hdet_eq, hsub1, Matrix.det_one, one_ne_zero, hacc, false_and]

/-- Exact integer determinant characterization of `vwIsSingular` for a scaled integer matrix
`A_int = D · P`. -/
theorem vwIsSingular_iff_int_padSubmatrix_det_zero {n k D : ℕ} (hD : 0 < D)
    (P : Matrix (Fin n × (Fin k → Bool)) (Fin n × (Fin k → Bool)) ℝ)
    (A_int : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ)
    (hA : ∀ i j : Fin (n * 2 ^ k),
      (A_int i j : ℝ) = (D : ℝ) * P (vwEquiv n k i) (vwEquiv n k j))
    (u : Fin (n * 2 ^ k)) :
    vwIsSingular P (vwEquiv n k u) ↔
      (@padSubmatrix (Fin (n * 2 ^ k)) ℤ _ _ _
        (fun v : Fin (n * 2 ^ k) => vwEquiv n k v ∈ vwSCC P (vwEquiv n k u))
        (Classical.decPred _)
        ((D : ℤ) • (1 : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ) - A_int)).det = 0 := by
  classical
  let e := vwEquiv n k
  let C : Set (Fin n × (Fin k → Bool)) := vwSCC P (e u)
  let Q : Fin (n * 2 ^ k) → Prop := fun v => e v ∈ C
  have hcast :
      (((padSubmatrix Q ((D : ℤ) • 1 - A_int)).det : ℤ) : ℝ) =
        (D : ℝ) ^ Fintype.card {v : Fin (n * 2 ^ k) // Q v} *
          (padSubmatrix (fun v => v ∈ C) (1 - P)).det := by
    rw [det_padSubmatrix, det_padSubmatrix]
    let f : {v : Fin (n * 2 ^ k) // Q v} ≃ {v : Fin n × (Fin k → Bool) // v ∈ C} :=
      { toFun := fun v => ⟨e v.1, v.2⟩
        invFun := fun v => ⟨e.symm v.1, by simp [Q, v.2]⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1) }
    have hmap :
        ((((D : ℤ) • (1 : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ) - A_int).submatrix
            (Subtype.val : {v : Fin (n * 2 ^ k) // Q v} → Fin (n * 2 ^ k))
            (Subtype.val : {v : Fin (n * 2 ^ k) // Q v} → Fin (n * 2 ^ k))).det : ℝ) =
          (((D : ℤ) • (1 : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ) - A_int).submatrix
            (Subtype.val : {v : Fin (n * 2 ^ k) // Q v} → Fin (n * 2 ^ k))
            (Subtype.val : {v : Fin (n * 2 ^ k) // Q v} → Fin (n * 2 ^ k)) |>.map
              (Int.castRingHom ℝ)).det := by
      simpa using (Int.castRingHom ℝ).map_det _
    rw [hmap]
    have hmat_eq :
        (((D : ℤ) • (1 : Matrix (Fin (n * 2 ^ k)) (Fin (n * 2 ^ k)) ℤ) - A_int).submatrix
          Subtype.val Subtype.val |>.map (Int.castRingHom ℝ)) =
        (D : ℝ) • (((1 - P).submatrix Subtype.val Subtype.val).submatrix f f) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, hA i j, f]
      by_cases hij : i = j
      · subst hij; simp [mul_sub, e]
      · have hene : e i ≠ e j := fun h => hij (e.injective h)
        simp [hij, hene, e]
    rw [hmat_eq, Matrix.det_smul, Matrix.det_submatrix_equiv_self f]
  have hDpos : (D : ℝ) ^ Fintype.card {v : Fin (n * 2 ^ k) // Q v} ≠ 0 := by positivity
  simp only [vwIsSingular]
  constructor
  · intro h0
    have hreal : (((padSubmatrix Q ((D : ℤ) • 1 - A_int)).det : ℤ) : ℝ) = 0 := by
      rw [hcast, h0, mul_zero]
    exact Int.cast_eq_zero.mp hreal
  · intro h0
    have hreal : (D : ℝ) ^ Fintype.card {v : Fin (n * 2 ^ k) // Q v} *
        (padSubmatrix (fun v => v ∈ C) (1 - P)).det = 0 := by
      rw [← hcast, h0, Int.cast_zero]
    exact (mul_eq_zero.mp hreal).resolve_left hDpos

/-! ### Exact Semantics of `vwProbVec` Across `V_rec`, `V_0`, and `V_?` -/

/-- Every irreducible principal submatrix of `vwProdMat` has Perron root `≤ 1`. -/
theorem perronRoot_vwProdMat_submatrix_le_one {n numAP : ℕ}
    (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (C : Set (Fin n × (Fin k → Bool))) [Fintype C]
    (hirr : ((vwProdMat M nodes stateVal k).submatrixClass C).IsIrreducible)
    [Nonempty C] :
    ((vwProdMat M nodes stateVal k).submatrixClass C).perronRoot ≤ 1 := by
  classical
  refine perronRoot_le_one_of_pow_colSum_le hirr (C := (n : ℝ)) fun r _ v => ?_
  calc ∑ u : C, (((vwProdMat M nodes stateVal k).submatrixClass C) ^ r) u v
      ≤ ∑ u : C, ((vwProdMat M nodes stateVal k) ^ r) u.1 v.1 :=
        Finset.sum_le_sum fun u _ =>
          Matrix.pow_submatrixClass_le_of_nonneg (vwProdMat_nonneg M nodes stateVal k) C r u v
    _ = ∑ u ∈ Finset.univ.filter (· ∈ C), ((vwProdMat M nodes stateVal k) ^ r) u v.1 :=
        (Finset.sum_subtype (p := (· ∈ C)) (Finset.univ.filter (· ∈ C)) (fun _ => by simp)
          (fun u => ((vwProdMat M nodes stateVal k) ^ r) u v.1)).symm
    _ ≤ ∑ u : Fin n × (Fin k → Bool), ((vwProdMat M nodes stateVal k) ^ r) u v.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun u =>
          vwProdMat_pow_nonneg M nodes stateVal k r u v.1
    _ ≤ (n : ℝ) := vwProdMat_pow_colSum_le M nodes stateVal k hvalid r v.1

section ProductSemantics

variable {n numAP : ℕ} [MeasurableSpace (Fin n)] [DiscreteMeasurableSpace (Fin n)]
variable (M : DTMC (Fin n) ℕ) (nodes : List StarDAGNode) (stateVal : ℕ → Fin n → Bool) (k : ℕ)

/-- On any singular SCC `C` of `P = vwProdMat`, `z = vwProbVec` is invariant inside `C`, vanishes
on every out-neighbor outside `C`, and paths starting in `C` stay in `C` almost surely. -/
theorem vwProbVec_singular_invariance
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    {u₀ : Fin n × (Fin k → Bool)}
    (hsing : vwIsSingular (vwProdMat M nodes stateVal k) u₀) :
    let P := vwProdMat M nodes stateVal k
    let z := vwProbVec M nodes k
    let C := vwSCC P u₀
    (∀ u ∈ C, ∀ v ∉ C, 0 < P u v → z v = 0) ∧
    (∀ u ∈ C, z u =
      ∑ v ∈ @Finset.univ C (@Subtype.fintype _ (· ∈ C) (Classical.decPred _) _), P u v.1 * z v.1) ∧
    (∀ u ∈ C, ∀ᵐ π ∂M.pathMeasure u.1,
      π ∈ M.ValidPaths u.1 → vwTruthAt nodes M k π 0 = u.2 →
        ∀ t : ℕ, (π t, vwTruthAt nodes M k π t) ∈ C) := by
  classical
  let P := vwProdMat M nodes stateVal k
  let z := vwProbVec M nodes k
  let C := vwSCC P u₀
  have hPnn : ∀ a b, 0 ≤ P a b := vwProdMat_nonneg M nodes stateVal k
  have hsing_iff := (vwIsSingular_iff_hasAccess_perronRoot_one hPnn
    (fun C' _ _ hC' => perronRoot_vwProdMat_submatrix_le_one M nodes stateVal k hvalid C' hC')
    u₀).mp hsing
  have hacc : Matrix.HasAccess P u₀ u₀ := hsing_iff.1
  have hperr1 : (P.submatrixClass C).perronRoot = 1 := hsing_iff.2
  have hcc_eq : C = P.communicatingClass u₀ := vwSCC_eq_communicatingClass hPnn hacc
  have hcomm : Matrix.IsCommunicatingClass P C := by
    rw [hcc_eq]; exact Matrix.isCommunicatingClass_communicatingClass hPnn hacc
  have hirr : (P.submatrixClass C).IsIrreducible := Matrix.isIrreducible_submatrixClass hPnn hcomm
  have : Nonempty C := ⟨⟨u₀, vwSCC_self P u₀⟩⟩
  obtain ⟨y, hy_pos, hPy⟩ := exists_pos_perron_eigenvector hirr.transpose
  rw [perronRoot_transpose hirr, hperr1, one_smul] at hPy
  have hharm : ∀ u : Fin n × (Fin k → Bool), z u = ∑ v, P u v * z v := fun u =>
    (congrFun (vwProdMat_mulVec_vwProbVec M nodes stateVal k hvalid hstate) u).symm
  have hsplit_u : ∀ u : C,
      z u.1 = (∑ v : C, P u.1 v.1 * z v.1) +
        ∑ v ∈ Finset.univ.filter (· ∉ C), P u.1 v * z v := by
    intro u
    rw [hharm u.1]
    have hdisj : Disjoint (Finset.univ.filter (· ∈ C)) (Finset.univ.filter (· ∉ C)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Finset.univ.filter (· ∈ C) ∪ Finset.univ.filter (· ∉ C) = Finset.univ := by
      ext v; simp [em]
    have htot := Finset.sum_union hdisj (f := fun v => P u.1 v * z v)
    rw [hunion] at htot
    rw [htot, Finset.sum_subtype (p := (· ∈ C)) (Finset.univ.filter (· ∈ C)) (fun _ => by simp)]
  have hdot_zero : ∑ u : C, y u * ∑ v ∈ Finset.univ.filter (· ∉ C), P u.1 v * z v = 0 := by
    have hsum1 : ∑ u : C, y u * z u.1 =
        (∑ u : C, y u * ∑ v : C, P u.1 v.1 * z v.1) +
        ∑ u : C, y u * ∑ v ∈ Finset.univ.filter (· ∉ C), P u.1 v * z v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [hsplit_u u, mul_add]
    have hsum2 : ∑ u : C, y u * ∑ v : C, P u.1 v.1 * z v.1 = ∑ v : C, y v * z v.1 := by
      calc ∑ u : C, y u * ∑ v : C, P u.1 v.1 * z v.1
          = ∑ v : C, ((P.submatrixClass C)ᵀ *ᵥ y) v * z v.1 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
              Matrix.submatrixClass_apply, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ v : C, y v * z v.1 := by
            refine Finset.sum_congr rfl fun v _ => by rw [congrFun hPy v]
    linarith
  have hout_zero : ∀ u ∈ C, ∀ v ∉ C, 0 < P u v → z v = 0 := by
    intro u huC v hvC hPuv
    have hterm_nn : ∀ u' : C, 0 ≤ y u' * ∑ w ∈ Finset.univ.filter (· ∉ C), P u'.1 w * z w :=
      fun u' => mul_nonneg (hy_pos u').le
        (Finset.sum_nonneg fun w _ => mul_nonneg (hPnn u'.1 w) (vwProbVec_nonneg M nodes k w))
    have hu_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => hterm_nn u')).mp
      hdot_zero ⟨u, huC⟩ (Finset.mem_univ _)
    have hinner := (mul_eq_zero.mp hu_zero).resolve_left (hy_pos ⟨u, huC⟩).ne'
    have hv_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => mul_nonneg (hPnn u w) (vwProbVec_nonneg M nodes k w))).mp
      hinner v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC⟩)
    exact (mul_eq_zero.mp hv_zero).resolve_left hPuv.ne'
  have hinv_C : ∀ u ∈ C, z u = ∑ v : C, P u v.1 * z v.1 := by
    intro u huC
    have h0 : ∑ v ∈ Finset.univ.filter (· ∉ C), P u v * z v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvC : v ∉ C := (Finset.mem_filter.mp hv).2
      by_cases hpos : 0 < P u v
      · rw [hout_zero u huC v hvC hpos, mul_zero]
      · rw [le_antisymm (not_lt.mp hpos) (hPnn u v), zero_mul]
    have hs := hsplit_u ⟨u, huC⟩
    rw [h0, add_zero] at hs
    exact hs
  refine ⟨hout_zero, hinv_C, ?_⟩
  intro u huC
  have hbad_null : ∀ (t : ℕ) (w : Fin n × (Fin k → Bool)),
      w ∉ C → (∃ u' ∈ C, 0 < P u' w) →
      M.pathMeasure u.1 {π | π t = w.1 ∧ vwTruthAt nodes M k π t = w.2} = 0 := by
    intro t w hwC ⟨u', hu'C, hPu'w⟩
    have hzw0 : z w = 0 := hout_zero u' hu'C w hwC hPu'w
    have hzw_meas : M.pathMeasure w.1 {π | vwTruthAt nodes M k π 0 = w.2} = 0 := by
      change vwProbVec M nodes k w = 0 at hzw0
      rw [vwProbVec_eq, DTMC.prob_eq_toReal] at hzw0
      exact (ENNReal.toReal_eq_zero_iff _).mp hzw0 |>.resolve_right (measure_ne_top _ _)
    have hsub : {π : ℕ → Fin n | π t = w.1 ∧ vwTruthAt nodes M k π t = w.2} ⊆
        ⋃ ρ ∈ (Finset.univ.filter (fun ρ : Fin (t + 1) → Fin n => ρ (Fin.last t) = w.1)),
          DTMC.Cylinder ρ ∩
            ((fun π => DTMC.suffixPath π t) ⁻¹' {π' | vwTruthAt nodes M k π' 0 = w.2}) := by
      intro π ⟨hπt, htr⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun i : Fin (t + 1) => π i.1, hπt, fun _ => rfl, ?_⟩
      have hts : vwTruthAt nodes M k (DTMC.suffixPath π t) 0 = vwTruthAt nodes M k π t :=
        vwTruthAt_suffixPath nodes M k π t
      rw [hts, htr]
    refine measure_mono_null hsub ?_
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun ρ hρ => ?_
    have hlast : ρ (Fin.last t) = w.1 := (Finset.mem_filter.mp hρ).2
    rw [M.pathMeasure_cylinder_inter_suffixPath u.1 ρ (measurableSet_vwTruthAt_eq nodes M k w.2),
      hlast, hzw_meas, mul_zero]
  have hae_no_exit : ∀ᵐ π ∂M.pathMeasure u.1,
      ∀ (t : ℕ) (w : Fin n × (Fin k → Bool)),
        w ∉ C → (∃ u' ∈ C, 0 < P u' w) → ¬ (π t = w.1 ∧ vwTruthAt nodes M k π t = w.2) := by
    rw [ae_all_iff]; intro t
    rw [ae_all_iff]; intro w
    by_cases hcond : w ∉ C ∧ ∃ u' ∈ C, 0 < P u' w
    · filter_upwards [compl_mem_ae_iff.mpr (hbad_null t w hcond.1 hcond.2)] with π hπ _ _
      exact hπ
    · filter_upwards with π hw1 hw2
      exact False.elim (hcond ⟨hw1, hw2⟩)
  filter_upwards [hae_no_exit] with π hπ hval htr0 t
  induction t with
  | zero =>
    rw [hval.1, htr0]; exact huC
  | succ t iht =>
    by_contra hnotC
    have hstepP :
        0 < P (π t, vwTruthAt nodes M k π t) (π (t + 1), vwTruthAt nodes M k π (t + 1)) := by
      simp only [P, vwProdMat_apply, vwTruthAt_isAtom nodes M stateVal k hvalid hstate π t,
        vwTruthAt_isAtom nodes M stateVal k hvalid hstate π (t + 1),
        vwTruthAt_isStep nodes M k hvalid π t, and_self, ↓reduceIte]
      exact hval.2 t
    exact hπ (t + 1) (π (t + 1), vwTruthAt nodes M k π (t + 1)) hnotC ⟨_, iht, hstepP⟩ ⟨rfl, rfl⟩

/-- Corollary 1A: on any **non-accepting** singular SCC `C`, `vwProbVec` vanishes identically. -/
theorem vwProbVec_eq_zero_of_singular_not_acc
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    {u₀ : Fin n × (Fin k → Bool)}
    (hsing : vwIsSingular (vwProdMat M nodes stateVal k) u₀)
    (hnotacc : ¬ vwAccSet nodes k (vwSCC (vwProdMat M nodes stateVal k) u₀)) :
    ∀ u ∈ vwSCC (vwProdMat M nodes stateVal k) u₀, vwProbVec M nodes k u = 0 := by
  intro u huC
  have hstay := (vwProbVec_singular_invariance M nodes stateVal k hvalid hstate hsing).2.2 u huC
  simp only [vwAccSet_iff, not_forall, not_exists, not_and] at hnotacc
  obtain ⟨j₀, hj₀⟩ := hnotacc
  have hnull : M.pathMeasure u.1 ({π | vwTruthAt nodes M k π 0 = u.2} ∩ M.ValidPaths u.1) = 0 := by
    by_contra hne
    have hvalid_ae : ∀ᵐ π ∂M.pathMeasure u.1, π ∈ M.ValidPaths u.1 := by
      rw [ae_iff]
      have h := measure_add_measure_compl (μ := M.pathMeasure u.1) (M.measurableSet_validPaths u.1)
      rw [M.pathMeasure_validPaths u.1, measure_univ] at h
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa [Set.compl_def] using h)
    have hstay_zero :
        M.pathMeasure u.1 ({π | vwTruthAt nodes M k π 0 = u.2} ∩ M.ValidPaths u.1) = 0 := by
      refine measure_mono_null (t := {π | ¬ (π ∈ M.ValidPaths u.1 →
        vwTruthAt nodes M k π 0 = u.2 → ∀ t, (π t, vwTruthAt nodes M k π t) ∈
          vwSCC (vwProdMat M nodes stateVal k) u₀)}) ?_ (ae_iff.mp hstay)
      intro π ⟨htr0, hval⟩ hall
      have hacc := vwTruthAt_accepts nodes M k hvalid π j₀ 0
      obtain ⟨t, _, ht⟩ := hacc
      exact hj₀ (π t, vwTruthAt nodes M k π t) (hall hval htr0 t) ht
    exact hne hstay_zero
  rw [vwProbVec_eq, ← M.prob_inter_validPaths, DTMC.prob_eq_toReal, hnull, ENNReal.toReal_zero]

/-- Doob `h`-transform positivity: every state `u₀ ∈ V_rec` has strictly positive probability
`0 < vwProbVec M nodes k u₀`. -/
theorem vwProbVec_pos_of_mem_vRec
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    {u₀ : Fin n × (Fin k → Bool)}
    (hrec : u₀ ∈ vwVRec (vwProdMat M nodes stateVal k) nodes) :
    0 < vwProbVec M nodes k u₀ := by
  classical
  let P := vwProdMat M nodes stateVal k
  let C := vwSCC P u₀
  have hPnn : ∀ a b, 0 ≤ P a b := vwProdMat_nonneg M nodes stateVal k
  have hsing_iff := (vwIsSingular_iff_hasAccess_perronRoot_one hPnn
    (fun C' _ _ hC' => perronRoot_vwProdMat_submatrix_le_one M nodes stateVal k hvalid C' hC')
    u₀).mp hrec.1
  have hacc_u₀ : Matrix.HasAccess P u₀ u₀ := hsing_iff.1
  have hperr1 : (P.submatrixClass C).perronRoot = 1 := hsing_iff.2
  have hcc_eq : C = P.communicatingClass u₀ := vwSCC_eq_communicatingClass hPnn hacc_u₀
  have hcomm : Matrix.IsCommunicatingClass P C := by
    rw [hcc_eq]; exact Matrix.isCommunicatingClass_communicatingClass hPnn hacc_u₀
  have hirr : (P.submatrixClass C).IsIrreducible := Matrix.isIrreducible_submatrixClass hPnn hcomm
  have : Nonempty C := ⟨⟨u₀, vwSCC_self P u₀⟩⟩
  obtain ⟨w, hw_pos, hPw⟩ := exists_pos_perron_eigenvector hirr
  rw [hperr1, one_smul] at hPw
  let u₀C : C := ⟨u₀, vwSCC_self P u₀⟩
  -- Construct the Doob h-transformed DTMC on state space C.
  let MC : DTMC C Unit :=
    { init := u₀C
      trans := fun u v => P u.1 v.1 * (w v / w u)
      trans_nonneg := fun u v =>
        mul_nonneg (hPnn u.1 v.1) (div_nonneg (hw_pos v).le (hw_pos u).le)
      trans_sum_one := fun u => by
        have hu := congrFun hPw u
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrixClass_apply] at hu
        calc ∑ v : C, P u.1 v.1 * (w v / w u)
            = (∑ v : C, P u.1 v.1 * w v) / w u := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun v _ => by ring
          _ = w u / w u := by rw [hu]
          _ = 1 := div_self (hw_pos u).ne'
      label := fun _ => ∅ }
  let : MeasurableSpace C := ⊤
  have : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  have hMC_reach : ∀ u v : C, MC.GraphReach u v := by
    intro u v
    have hstep_iff : ∀ a b : C, MC.StepRel a b ↔ 0 < P a.1 b.1 := fun a b => by
      simp only [DTMC.stepRel_iff, MC]
      exact ⟨fun h => pos_of_mul_pos_left h (div_nonneg (hw_pos b).le (hw_pos a).le),
        fun h => mul_pos h (div_pos (hw_pos b) (hw_pos a))⟩
    have hacc_uv : Matrix.HasAccess (P.submatrixClass C) u v := hirr.hasAccess u v
    obtain ⟨m, hm1, hmpos⟩ := (Matrix.hasAccess_def _ u v).mp hacc_uv
    have hreach_C : vwReach (P.submatrixClass C) u v :=
      (vwReach_iff_eq_or_hasAccess
        (fun a b => by simpa [Matrix.submatrixClass_apply] using hPnn a.1 b.1) u v).mpr
        (Or.inr hacc_uv)
    clear hacc_uv m hm1 hmpos
    induction hreach_C with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact Relation.ReflTransGen.tail ih
        ((hstep_iff a b).mpr (by simpa [vwStep, Matrix.submatrixClass_apply] using hab))
  let proj : (ℕ → C) → (ℕ → Fin n) := fun γ t => (γ t).1.1
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.2 fun t =>
      (measurable_of_countable (fun x : C => x.1.1)).comp (measurable_pi_apply t)
  -- Almost every path of MC projects into {π | vwTruthAt π 0 = u₀.2}.
  have hMC_ae_sat : ∀ᵐ γ ∂MC.pathMeasure u₀C, vwTruthAt nodes M k (proj γ) 0 = u₀.2 := by
    filter_upwards [MC.ae_eventually_bscc_buchi u₀C] with γ ⟨hval, m, _, _, hm_inf⟩
    have hstepP : ∀ t, 0 < P (γ t).1 (γ (t + 1)).1 := fun t => by
      have ht := hval.2 t
      exact pos_of_mul_pos_left ht (div_nonneg (hw_pos _).le (hw_pos _).le)
    have hat : ∀ t, vwIsAtom nodes stateVal k (proj γ t) (γ t).1.2 = true := fun t => by
      have hp := hstepP t
      rw [show P = vwProdMat M nodes stateVal k from rfl, vwProdMat_apply] at hp
      split_ifs at hp with h
      · exact h.1
      · exact False.elim (lt_irrefl 0 hp)
    have hst : ∀ t, vwIsStep nodes k (γ t).1.2 (γ (t + 1)).1.2 = true := fun t => by
      have hp := hstepP t
      rw [show P = vwProdMat M nodes stateVal k from rfl, vwProdMat_apply] at hp
      split_ifs at hp with h
      · exact h.2.2
      · exact False.elim (lt_irrefl 0 hp)
    have hacc_run : vwAccepts nodes k (fun t => (γ t).1.2) := by
      intro j t₀
      obtain ⟨v, hvC, hvj⟩ := hrec.2 j
      obtain ⟨t, ht0, hγt⟩ := hm_inf ⟨v, hvC⟩ (hMC_reach (γ m) ⟨v, hvC⟩) t₀
      exact ⟨t, ht0, by simpa [hγt] using hvj⟩
    have huniq := vw_unique_accepting_run nodes M stateVal k hvalid hstate (proj γ)
      (fun t => (γ t).1.2) hat hst hacc_run
    have h0 := congrFun huniq 0
    rw [← h0, hval.1]
  have hν_eq_one : ((MC.pathMeasure u₀C).map proj) {π | vwTruthAt nodes M k π 0 = u₀.2} = 1 := by
    rw [Measure.map_apply hproj_meas (measurableSet_vwTruthAt_eq nodes M k u₀.2)]
    have hcompl : MC.pathMeasure u₀C (proj ⁻¹' {π | vwTruthAt nodes M k π 0 = u₀.2})ᶜ = 0 :=
      ae_iff.mp hMC_ae_sat
    have hadd := measure_add_measure_compl (μ := MC.pathMeasure u₀C)
      (hproj_meas (measurableSet_vwTruthAt_eq nodes M k u₀.2))
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  -- Upper bound on cylinders: ((MC.pathMeasure u₀C).map proj) ≤ K • M.pathMeasure u₀.1.
  obtain ⟨u_max, _, hw_max⟩ := Finset.univ.exists_max_image w ⟨u₀C, Finset.mem_univ u₀C⟩
  set Kreal : ℝ := (Fintype.card C : ℝ) * (w u_max / w u₀C)
  have hKreal_pos : 0 < Kreal :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (div_pos (hw_pos u_max) (hw_pos u₀C))
  let K : ℝ≥0 := ⟨Kreal, hKreal_pos.le⟩
  have hcyl_le : ∀ (m : ℕ) (σ : Fin (m + 1) → Fin n),
      ((MC.pathMeasure u₀C).map proj) (DTMC.Cylinder σ) ≤
        (K : ℝ≥0∞) * M.pathMeasure u₀.1 (DTMC.Cylinder σ) := by
    intro m σ
    rw [Measure.map_apply hproj_meas (DTMC.measurableSet_cylinder σ)]
    let lifts : Finset (Fin (m + 1) → C) :=
      Finset.univ.filter (fun τ =>
        τ 0 = u₀C ∧ (∀ i : Fin (m + 1), (τ i).1.1 = σ i) ∧
        ∀ j : Fin m, 0 < P (τ j.castSucc).1 (τ j.succ).1)
    have hpre_sub : proj ⁻¹' DTMC.Cylinder σ ∩ MC.ValidPaths u₀C ⊆
        ⋃ τ ∈ lifts, DTMC.Cylinder τ := by
      intro γ ⟨hσ, hval⟩
      simp only [Set.mem_iUnion, lifts, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i : Fin (m + 1) => γ i.1, ⟨hval.1, fun i => hσ i, fun j => ?_⟩, fun _ => rfl⟩
      have hj := hval.2 j.1
      exact pos_of_mul_pos_left hj (div_nonneg (hw_pos _).le (hw_pos _).le)
    have hstep1 : MC.pathMeasure u₀C (proj ⁻¹' DTMC.Cylinder σ) ≤
        ∑ τ ∈ lifts, MC.pathMeasure u₀C (DTMC.Cylinder τ) := by
      rw [← MC.pathMeasure_inter_validPaths u₀C]
      exact (measure_mono hpre_sub).trans (measure_biUnion_finset_le _ _)
    -- By reverse determinism, τ ∈ lifts is uniquely determined by its final state τ (Fin.last m).
    have hcard_lifts : lifts.card ≤ Fintype.card C := by
      have hinj : Set.InjOn (fun τ : Fin (m + 1) → C => τ (Fin.last m)) (lifts : Set _) := by
        intro τ₁ h₁ τ₂ h₂ hlast
        simp only [Finset.mem_coe, lifts, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        funext i
        have hback : ∀ d (hd : d ≤ m), τ₁ ⟨m - d, by omega⟩ = τ₂ ⟨m - d, by omega⟩ := by
          intro d hd
          induction d with
          | zero => exact hlast
          | succ d ihd =>
            have hnext := ihd (by omega)
            have hj1 := h₁.2.2 ⟨m - (d + 1), by omega⟩
            have hj2 := h₂.2.2 ⟨m - (d + 1), by omega⟩
            have hsucc_eq : (⟨m - (d + 1), by omega⟩ : Fin m).succ = ⟨m - d, by omega⟩ := by
              ext; simp; omega
            rw [hsucc_eq] at hj1 hj2
            rw [show P = vwProdMat M nodes stateVal k from rfl, vwProdMat_apply] at hj1 hj2
            split_ifs at hj1 with hc1
            · split_ifs at hj2 with hc2
              · have hst_eq : (τ₁ ⟨m - (d + 1), by omega⟩).1.1 =
                    (τ₂ ⟨m - (d + 1), by omega⟩).1.1 := by
                  rw [h₁.2.1, h₂.2.1]
                have hat1 := (vwIsAtom_and_vwIsStep_iff_eq_prevAtom nodes stateVal k hvalid
                  (τ₁ ⟨m - (d + 1), by omega⟩).1.1 _ _).mp ⟨hc1.1, hc1.2.2⟩
                have hat2 := (vwIsAtom_and_vwIsStep_iff_eq_prevAtom nodes stateVal k hvalid
                  (τ₂ ⟨m - (d + 1), by omega⟩).1.1 _ _).mp ⟨hc2.1, hc2.2.2⟩
                rw [← hnext, ← hst_eq] at hat2
                exact Subtype.ext (Prod.ext hst_eq (hat1.trans hat2.symm))
              · exact False.elim (lt_irrefl 0 hj2)
            · exact False.elim (lt_irrefl 0 hj1)
        have hsub : m - (m - i.1) = i.1 := by omega
        have hres := hback (m - i.1) (by omega)
        simpa [hsub] using hres
      calc lifts.card = (lifts.image fun τ => τ (Fin.last m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card C := Finset.card_univ
    -- Each lift τ ∈ lifts has weight ≤ (w u_max / w u₀C) * M.pathMeasure u₀.1 (Cylinder σ).
    have hterm_le : ∀ τ ∈ lifts,
        MC.pathMeasure u₀C (DTMC.Cylinder τ) ≤
          ENNReal.ofReal (w u_max / w u₀C) * M.pathMeasure u₀.1 (DTMC.Cylinder σ) := by
      intro τ hτ
      simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rw [MC.pathMeasure_cylinder u₀C τ, M.pathMeasure_cylinder u₀.1 σ]
      have hσ0 : σ 0 = u₀.1 := by rw [← hτ.2.1 0, hτ.1]
      simp only [hτ.1, hσ0, ↓reduceIte]
      have hprod_eq :
          (∏ j : Fin m, ENNReal.ofReal (MC.trans (τ j.castSucc) (τ j.succ))) =
            ENNReal.ofReal (w (τ (Fin.last m)) / w (τ 0)) *
              ∏ j : Fin m, ENNReal.ofReal (M.trans (σ j.castSucc) (σ j.succ)) := by
        have hreal :
            (∏ j : Fin m, MC.trans (τ j.castSucc) (τ j.succ)) =
              (w (τ (Fin.last m)) / w (τ 0)) *
                ∏ j : Fin m, M.trans (σ j.castSucc) (σ j.succ) := by
          have hstep_eq : ∀ j : Fin m,
              MC.trans (τ j.castSucc) (τ j.succ) =
                (w (τ j.succ) / w (τ j.castSucc)) * M.trans (σ j.castSucc) (σ j.succ) := by
            intro j
            have hp := hτ.2.2 j
            simp only [MC, P, vwProdMat_apply] at hp ⊢
            split_ifs at hp ⊢ with h
            · rw [hτ.2.1, hτ.2.1]; ring
            · exact False.elim (lt_irrefl 0 hp)
          simp_rw [hstep_eq, Finset.prod_mul_distrib]
          congr 1
          have htele : ∀ (r : ℕ) (γ : Fin (r + 1) → C),
              ∏ j : Fin r, w (γ j.succ) / w (γ j.castSucc) = w (γ (Fin.last r)) / w (γ 0) := by
            intro r
            induction r with
            | zero => intro γ; simp [div_self (hw_pos _).ne']
            | succ r ihr =>
              intro γ
              rw [Fin.prod_univ_castSucc]
              simp_rw [← Fin.castSucc_succ]
              rw [ihr (fun i => γ i.castSucc)]
              simp only [Fin.castSucc_zero, Fin.succ_last]
              field_simp [(hw_pos _).ne']
          exact htele m τ
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => MC.trans_nonneg _ _),
          ← ENNReal.ofReal_prod_of_nonneg (fun j _ => M.trans_nonneg _ _),
          ← ENNReal.ofReal_mul (div_nonneg (hw_pos _).le (hw_pos _).le), hreal]
      rw [hprod_eq, hτ.1]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right (hw_max (τ (Fin.last m)) (Finset.mem_univ _))
            (hw_pos u₀C).le)) zero_le
    calc MC.pathMeasure u₀C (proj ⁻¹' DTMC.Cylinder σ)
        ≤ ∑ τ ∈ lifts, MC.pathMeasure u₀C (DTMC.Cylinder τ) := hstep1
      _ ≤ ∑ _τ ∈ lifts, ENNReal.ofReal (w u_max / w u₀C) * M.pathMeasure u₀.1 (DTMC.Cylinder σ) :=
          Finset.sum_le_sum hterm_le
      _ = (lifts.card : ℝ≥0∞) *
            (ENNReal.ofReal (w u_max / w u₀C) * M.pathMeasure u₀.1 (DTMC.Cylinder σ)) := by
          simp
      _ ≤ (Fintype.card C : ℝ≥0∞) *
            (ENNReal.ofReal (w u_max / w u₀C) * M.pathMeasure u₀.1 (DTMC.Cylinder σ)) := by
          gcongr
      _ = (K : ℝ≥0∞) * M.pathMeasure u₀.1 (DTMC.Cylinder σ) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_eq_coe_nnreal hKreal_pos.le
  have hcmp := measure_le_smul_of_cylinder_le K hcyl_le {π | vwTruthAt nodes M k π 0 = u₀.2}
  rw [hν_eq_one] at hcmp
  have hmeas_ne0 : M.pathMeasure u₀.1 {π | vwTruthAt nodes M k π 0 = u₀.2} ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcmp
    exact one_ne_zero (le_antisymm hcmp zero_le)
  rw [vwProbVec_eq, DTMC.prob_eq_toReal]
  exact ENNReal.toReal_pos hmeas_ne0 (measure_ne_top _ _)

/-- The state-space projection `B = π₁(C)` of any accepting singular SCC `C ⊆ V_rec` is a BSCC
of `M`, and `∑_{a : (s, a) ∈ C} z(s, a) = 1` for every `s ∈ B`. -/
theorem vwVRec_proj_bscc_and_sum_eq_one
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    {u₀ : Fin n × (Fin k → Bool)}
    (hrec : u₀ ∈ vwVRec (vwProdMat M nodes stateVal k) nodes) :
    let P := vwProdMat M nodes stateVal k
    let C := vwSCC P u₀
    let B : Set (Fin n) := {s | ∃ a : Fin k → Bool, (s, a) ∈ C}
    M.InBSCC u₀.1 ∧
    (∀ s ∈ B,
      ∑ a : Fin k → Bool,
        @ite ℝ ((s, a) ∈ C) (Classical.propDecidable _) (vwProbVec M nodes k (s, a)) 0 = 1) := by
  classical
  let P := vwProdMat M nodes stateVal k
  let z := vwProbVec M nodes k
  let C := vwSCC P u₀
  let B : Set (Fin n) := {s | ∃ a : Fin k → Bool, (s, a) ∈ C}
  have hPnn : ∀ a b, 0 ≤ P a b := vwProdMat_nonneg M nodes stateVal k
  have hsing_iff := (vwIsSingular_iff_hasAccess_perronRoot_one hPnn
    (fun C' _ _ hC' => perronRoot_vwProdMat_submatrix_le_one M nodes stateVal k hvalid C' hC')
    u₀).mp hrec.1
  have hacc_u₀ : Matrix.HasAccess P u₀ u₀ := hsing_iff.1
  have hperr1 : (P.submatrixClass C).perronRoot = 1 := hsing_iff.2
  have hcc_eq : C = P.communicatingClass u₀ := vwSCC_eq_communicatingClass hPnn hacc_u₀
  have hcomm : Matrix.IsCommunicatingClass P C := by
    rw [hcc_eq]; exact Matrix.isCommunicatingClass_communicatingClass hPnn hacc_u₀
  have hirr : (P.submatrixClass C).IsIrreducible := Matrix.isIrreducible_submatrixClass hPnn hcomm
  have : Nonempty C := ⟨⟨u₀, vwSCC_self P u₀⟩⟩
  have : Nonempty B := ⟨⟨u₀.1, u₀.2, vwSCC_self P u₀⟩⟩
  -- Step 1: Reverse-determinism power comparison between P|_C and Q := M|_B.
  let Q : Matrix B B ℝ := (Matrix.of M.trans).submatrixClass B
  have hQ_nn : ∀ i j : B, 0 ≤ Q i j := fun i j => M.trans_nonneg i.1 j.1
  have hPC_pow_nn : ∀ (r : ℕ) (u v : C), 0 ≤ ((P.submatrixClass C) ^ r) u v := by
    intro r
    induction r with
    | zero => intro u v; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ r ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg (hPnn u.1 w.1) (ih w v)
  have hsum_C_split : ∀ (f : C → ℝ),
      ∑ w : C, f w =
        ∑ t : B, ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => (t.1, b) ∈ C),
          if h : (t.1, b) ∈ C then f ⟨(t.1, b), h⟩ else 0 := by
    intro f
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (w : C) _ => (⟨⟨w.1.1, w.1.2, w.2⟩, w.1.2⟩ :
        Σ t : B, Fin k → Bool)) ?_ ?_ ?_ ?_
    · intro w _
      simp [w.2]
    · intro w₁ _ w₂ _ heq
      have h1 : (⟨w₁.1.1, w₁.1.2, w₁.2⟩ : B) = ⟨w₂.1.1, w₂.1.2, w₂.2⟩ := congrArg Sigma.fst heq
      have h1' : w₁.1.1 = w₂.1.1 := congrArg Subtype.val h1
      have h2 : w₁.1.2 = w₂.1.2 := eq_of_heq (by simpa using congrArg Sigma.snd heq)
      exact Subtype.ext (Prod.ext h1' h2)
    · intro ⟨t, b⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem
      exact ⟨⟨(t.1, b), hmem⟩, Finset.mem_univ _, rfl⟩
    · intro w _
      simp [w.2]
  have hcol_le_Q : ∀ (r : ℕ) (s s' : B) (a' : Fin k → Bool) (ha' : (s'.1, a') ∈ C),
      ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
        (if h : (s.1, a) ∈ C then ((P.submatrixClass C) ^ r) ⟨(s.1, a), h⟩ ⟨(s'.1, a'), ha'⟩
          else 0) ≤
      (Q ^ r) s s' := by
    intro r
    induction r with
    | zero =>
      intro s s' a' ha'
      simp only [pow_zero, Matrix.one_apply]
      by_cases hss' : s = s'
      · subst hss'
        simp only [↓reduceIte]
        have hrew : ∀ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
            (if h : (s.1, a) ∈ C then
              (if (⟨(s.1, a), h⟩ : C) = ⟨(s.1, a'), ha'⟩ then (1 : ℝ) else 0) else 0) =
            if a = a' then 1 else 0 := by
          intro a ha
          have haC : (s.1, a) ∈ C := (Finset.mem_filter.mp ha).2
          simp only [haC, ↓reduceDIte, Subtype.ext_iff, Prod.mk.injEq, true_and]
        rw [Finset.sum_congr rfl hrew]
        simp [ha']
      · simp only [hss', ↓reduceIte]
        refine (Finset.sum_eq_zero fun a ha => ?_).le
        have haC : (s.1, a) ∈ C := (Finset.mem_filter.mp ha).2
        have hne : (⟨(s.1, a), haC⟩ : C) ≠ ⟨(s'.1, a'), ha'⟩ := fun h =>
          hss' (Subtype.ext (congrArg (fun x : C => x.1.1) h))
        simp [haC, hne]
    | succ r ih =>
      intro s s' a' ha'
      have hterm_eq : ∀ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
          (if h : (s.1, a) ∈ C then
              ((P.submatrixClass C) ^ (r + 1)) ⟨(s.1, a), h⟩ ⟨(s'.1, a'), ha'⟩
            else 0) =
          ∑ w : C, (if (s.1, a) ∈ C then P (s.1, a) w.1 else 0) *
            ((P.submatrixClass C) ^ r) w ⟨(s'.1, a'), ha'⟩ := by
        intro a ha
        have haC : (s.1, a) ∈ C := (Finset.mem_filter.mp ha).2
        simp only [haC, ↓reduceDIte, ↓reduceIte, pow_succ', Matrix.mul_apply,
          Matrix.submatrixClass_apply]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
      calc ∑ w : C,
              ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
                (if (s.1, a) ∈ C then P (s.1, a) w.1 else 0) *
                  ((P.submatrixClass C) ^ r) w ⟨(s'.1, a'), ha'⟩
          = ∑ w : C,
              (∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C), P (s.1, a) w.1) *
                ((P.submatrixClass C) ^ r) w ⟨(s'.1, a'), ha'⟩ := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
        _ ≤ ∑ w : C, M.trans s.1 w.1.1 * ((P.submatrixClass C) ^ r) w ⟨(s'.1, a'), ha'⟩ := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hPC_pow_nn r w _)
            exact (Finset.sum_le_univ_sum_of_nonneg fun a => hPnn (s.1, a) w.1).trans
              (vwProdMat_colSum_atom_le M nodes stateVal k hvalid s.1 w.1.1 w.1.2)
        _ = ∑ t : B, M.trans s.1 t.1 *
              ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => (t.1, b) ∈ C),
                if h : (t.1, b) ∈ C then ((P.submatrixClass C) ^ r) ⟨(t.1, b), h⟩ ⟨(s'.1, a'), ha'⟩
                else 0 := by
            rw [hsum_C_split]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbC : (t.1, b) ∈ C := (Finset.mem_filter.mp hb).2
            simp [hbC]
        _ ≤ ∑ t : B, M.trans s.1 t.1 * (Q ^ r) t s' := by
            refine Finset.sum_le_sum fun t _ =>
              mul_le_mul_of_nonneg_left (ih t s' a' ha') (M.trans_nonneg s.1 t.1)
        _ = (Q ^ (r + 1)) s s' := by
            rw [pow_succ', Matrix.mul_apply]
            rfl
  -- Step 2: Q is irreducible.
  have hQ_irr : Q.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_forall_hasAccess hQ_nn]
    intro s₁ s₂
    obtain ⟨a₁, ha₁⟩ := s₁.2
    obtain ⟨a₂, ha₂⟩ := s₂.2
    have haccC : Matrix.HasAccess (P.submatrixClass C) ⟨(s₁.1, a₁), ha₁⟩ ⟨(s₂.1, a₂), ha₂⟩ :=
      hirr.hasAccess _ _
    obtain ⟨m, hm1, hmpos⟩ := (Matrix.hasAccess_def _ _ _).mp haccC
    have hle : ((P.submatrixClass C) ^ m) ⟨(s₁.1, a₁), ha₁⟩ ⟨(s₂.1, a₂), ha₂⟩ ≤ (Q ^ m) s₁ s₂ := by
      have hsingle :
          ((P.submatrixClass C) ^ m) ⟨(s₁.1, a₁), ha₁⟩ ⟨(s₂.1, a₂), ha₂⟩ ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s₁.1, a) ∈ C),
              if h : (s₁.1, a) ∈ C then
                ((P.submatrixClass C) ^ m) ⟨(s₁.1, a), h⟩ ⟨(s₂.1, a₂), ha₂⟩
              else 0 := by
        have hmem : a₁ ∈ Finset.univ.filter (fun a : Fin k → Bool => (s₁.1, a) ∈ C) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ha₁⟩
        have hs := Finset.single_le_sum
          (f := fun a => if h : (s₁.1, a) ∈ C then
            ((P.submatrixClass C) ^ m) ⟨(s₁.1, a), h⟩ ⟨(s₂.1, a₂), ha₂⟩ else 0)
          (fun a _ => by
            split_ifs
            · exact hPC_pow_nn m _ _
            · exact le_rfl) hmem
        simpa [ha₁] using hs
      exact hsingle.trans (hcol_le_Q m s₁ s₂ a₂ ha₂)
    exact (Matrix.hasAccess_def Q s₁ s₂).mpr ⟨m, hm1, lt_of_lt_of_le hmpos hle⟩
  -- Step 3: B is closed in M, hence a BSCC.
  have hQ_row_le : ∀ s : B, ∑ t : B, Q s t ≤ 1 := by
    intro s
    calc ∑ t : B, M.trans s.1 t.1
        = ∑ t ∈ Finset.univ.filter (· ∈ B), M.trans s.1 t :=
          (Finset.sum_subtype (p := (· ∈ B)) (Finset.univ.filter (· ∈ B)) (fun _ => by simp)
            (fun t => M.trans s.1 t)).symm
      _ ≤ ∑ t : Fin n, M.trans s.1 t :=
          Finset.sum_le_univ_sum_of_nonneg fun t => M.trans_nonneg s.1 t
      _ = 1 := M.trans_sum_one s.1
  have hQ_row_eq : ∀ s : B, ∑ t : B, Q s t = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀B, hs₀B⟩ := hnot
    have hstrict : ∑ t : B, Q s₀B t < 1 := lt_of_le_of_ne (hQ_row_le s₀B) hs₀B
    have hρ_lt : Q.perronRoot < 1 :=
      perronRoot_lt_one_of_substochastic_strict hQ_irr hQ_row_le ⟨s₀B, hstrict⟩
    obtain ⟨v, hv_pos, hQv⟩ := exists_pos_perron_eigenvector hQ_irr
    have hρ_nn : 0 ≤ Q.perronRoot := Matrix.perronRoot_nonneg Q
    have hpow_v : ∀ r : ℕ, (Q ^ r) *ᵥ v = (Q.perronRoot ^ r) • v := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul, hQv, smul_smul, pow_succ']
        ring_nf
    obtain ⟨t_max, _, hv_max⟩ := Finset.univ.exists_max_image v ⟨s₀B, Finset.mem_univ s₀B⟩
    obtain ⟨t_min, _, hv_min⟩ := Finset.univ.exists_min_image v ⟨s₀B, Finset.mem_univ s₀B⟩
    have hQ_pow_nn : ∀ (r : ℕ) (i j : B), 0 ≤ (Q ^ r) i j := by
      intro r
      induction r with
      | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
      | succ r ihr =>
        intro i j; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (hQ_nn i w) (ihr w j)
    have hQ_entry_le : ∀ (r : ℕ) (i j : B),
        (Q ^ r) i j ≤ (v t_max / v t_min) * Q.perronRoot ^ r := by
      intro r i j
      have hterm : (Q ^ r) i j * v j ≤ ((Q ^ r) *ᵥ v) i :=
        Finset.single_le_sum (fun w _ => mul_nonneg (hQ_pow_nn r i w) (hv_pos w).le)
          (Finset.mem_univ j)
      have hv_eq : ((Q ^ r) *ᵥ v) i = Q.perronRoot ^ r * v i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hpow_v r) i
      have h1 : (Q ^ r) i j * v t_min ≤ Q.perronRoot ^ r * v t_max := by
        have hlo : (Q ^ r) i j * v t_min ≤ (Q ^ r) i j * v j :=
          mul_le_mul_of_nonneg_left (hv_min j (Finset.mem_univ j)) (hQ_pow_nn r i j)
        have hhi : Q.perronRoot ^ r * v i ≤ Q.perronRoot ^ r * v t_max :=
          mul_le_mul_of_nonneg_left (hv_max i (Finset.mem_univ i)) (pow_nonneg hρ_nn r)
        linarith
      have hdiv : (Q ^ r) i j ≤ (Q.perronRoot ^ r * v t_max) / v t_min :=
        (le_div_iff₀ (hv_pos t_min)).mpr h1
      linarith [show (Q.perronRoot ^ r * v t_max) / v t_min =
        (v t_max / v t_min) * Q.perronRoot ^ r by ring]
    set Kq : ℝ := (Fintype.card B : ℝ) * (v t_max / v t_min)
    have hKq_pos : 0 < Kq :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (div_pos (hv_pos t_max) (hv_pos t_min))
    have htend : Filter.Tendsto (fun r : ℕ => Kq * Q.perronRoot ^ r) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).const_mul Kq
    obtain ⟨r₀, hr₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    set r := max r₀ 1
    have hr_pos : 0 < r := by omega
    have hr_lt1 : Kq * Q.perronRoot ^ r < 1 := by
      have hdist := hr₀ r (le_max_left r₀ 1)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hKq_pos.le (pow_nonneg hρ_nn r))] at hdist
      exact hdist
    have hrow_tr : ∀ w : C, ∑ u : C, (((P.submatrixClass C)ᵀ ^ r) w u) < 1 := by
      intro w
      have htr : ((P.submatrixClass C)ᵀ ^ r) = ((P.submatrixClass C) ^ r)ᵀ :=
        (Matrix.transpose_pow _ r).symm
      rw [htr]
      calc ∑ u : C, ((P.submatrixClass C) ^ r) u w
          = ∑ s : B, ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
              if h : (s.1, a) ∈ C then ((P.submatrixClass C) ^ r) ⟨(s.1, a), h⟩ w else 0 :=
            hsum_C_split _
        _ ≤ ∑ s : B, (Q ^ r) s ⟨w.1.1, w.1.2, w.2⟩ :=
            Finset.sum_le_sum fun s _ => hcol_le_Q r s ⟨w.1.1, w.1.2, w.2⟩ w.1.2 w.2
        _ ≤ ∑ _s : B, (v t_max / v t_min) * Q.perronRoot ^ r :=
            Finset.sum_le_sum fun s _ => hQ_entry_le r s _
        _ = Kq * Q.perronRoot ^ r := by simp [Kq, mul_assoc]
        _ < 1 := hr_lt1
    have hlt1 := Matrix.perronRoot_lt_of_pow_rowSum_lt (A := (P.submatrixClass C)ᵀ)
      (fun a b => hPnn b.1 a.1) hr_pos hrow_tr
    rw [perronRoot_transpose hirr, hperr1, one_pow] at hlt1
    exact lt_irrefl 1 hlt1
  have hB_closed : ∀ s ∈ B, ∀ t : Fin n, M.StepRel s t → t ∈ B := by
    intro s hs t hst
    by_contra htB
    have hle : M.trans s t + ∑ u ∈ Finset.univ.filter (· ∈ B), M.trans s u ≤
        ∑ u : Fin n, M.trans s u := by
      have hmem : t ∉ Finset.univ.filter (· ∈ B) := by simp [htB]
      rw [← Finset.sum_insert hmem]
      exact Finset.sum_le_univ_sum_of_nonneg fun u => M.trans_nonneg s u
    have hsumB : ∑ u ∈ Finset.univ.filter (· ∈ B), M.trans s u = 1 := by
      rw [Finset.sum_subtype (p := (· ∈ B)) (Finset.univ.filter (· ∈ B)) (fun _ => by simp)]
      simpa [Q, Matrix.submatrixClass_apply] using hQ_row_eq ⟨s, hs⟩
    have hst' : 0 < M.trans s t := hst
    linarith [M.trans_sum_one s, hst']
  have hB_reach : ∀ s₁ ∈ B, ∀ s₂ ∈ B, M.GraphReach s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hacc := (Matrix.isIrreducible_iff_forall_hasAccess hQ_nn).mp hQ_irr ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    have hrQ : vwReach Q ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ :=
      (vwReach_iff_eq_or_hasAccess hQ_nn ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).mpr (Or.inr hacc)
    have hlift : ∀ x y : B, vwReach Q x y → M.GraphReach x.1 y.1 := fun x y h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b d _ hbd ih => exact Relation.ReflTransGen.tail ih hbd
    exact hlift ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hrQ
  have hu₀_inBSCC : M.InBSCC u₀.1 := by
    intro s hs
    have hsB : s ∈ B := by
      have hu₀B : u₀.1 ∈ B := ⟨u₀.2, vwSCC_self P u₀⟩
      clear hB_reach
      induction hs with
      | refl => exact hu₀B
      | @tail b d _ hbd ih => exact hB_closed b ih d hbd
    exact hB_reach s hsB u₀.1 ⟨u₀.2, vwSCC_self P u₀⟩
  -- Step 4: f(s) = ∑_{a : (s, a) ∈ C} z(s, a) satisfies f ≤ Q *ᵥ f, so C is closed under
  -- reverse-deterministic predecessors inside B.
  have hinv_C := (vwProbVec_singular_invariance M nodes stateVal k hvalid hstate hrec.1).2.1
  have hstay_C := (vwProbVec_singular_invariance M nodes stateVal k hvalid hstate hrec.1).2.2
  have hzC_pos : ∀ u : C, 0 < z u.1 := fun u =>
    vwProbVec_pos_of_mem_vRec M nodes stateVal k hvalid hstate
      ⟨(vwIsSingular_of_mem_vwSCC u.2).mpr hrec.1, by rw [vwSCC_eq_of_mem u.2]; exact hrec.2⟩
  let f : B → ℝ := fun s =>
    ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C), z (s.1, a)
  have hf_le : ∀ s : B, f s ≤ (Q *ᵥ f) s := by
    intro s
    have hrew : f s =
        ∑ w : C, (∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
          P (s.1, a) w.1) * z w.1 := by
      calc f s
          = ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
              ∑ w : C, P (s.1, a) w.1 * z w.1 :=
            Finset.sum_congr rfl fun a ha => hinv_C (s.1, a) (Finset.mem_filter.mp ha).2
        _ = ∑ w : C, ∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
              P (s.1, a) w.1 * z w.1 := Finset.sum_comm
        _ = ∑ w : C, (∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool => (s.1, a) ∈ C),
              P (s.1, a) w.1) * z w.1 :=
            Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
    have hQf : (Q *ᵥ f) s = ∑ w : C, M.trans s.1 w.1.1 * z w.1 := by
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrixClass_apply, Matrix.of_apply, f]
      rw [hsum_C_split]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_filter.mp hb).2]
    rw [hrew, hQf]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hzC_pos w).le
    exact (Finset.sum_le_univ_sum_of_nonneg fun a => hPnn (s.1, a) w.1).trans
      (vwProdMat_colSum_atom_le M nodes stateVal k hvalid s.1 w.1.1 w.1.2)
  -- Stationary distribution π_B > 0 of Q (Qᵀ *ᵥ π_B = π_B).
  obtain ⟨πB, hπB_pos, hQπB⟩ := exists_pos_perron_eigenvector hQ_irr.transpose
  have hQ_perr1 : Q.perronRoot = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hQ_irr zero_le_one (fun _ => zero_lt_one)
      (funext fun s => by simpa [Matrix.mulVec, dotProduct] using hQ_row_eq s)
  rw [perronRoot_transpose hQ_irr, hQ_perr1, one_smul] at hQπB
  have hf_eq : ∀ s : B, f s = (Q *ᵥ f) s := by
    have hdot_eq : ∑ s : B, πB s * ((Q *ᵥ f) s - f s) = 0 := by
      have h1 : ∑ s : B, πB s * (Q *ᵥ f) s = ∑ s : B, πB s * f s := by
        calc ∑ s : B, πB s * (Q *ᵥ f) s
            = ∑ t : B, (Qᵀ *ᵥ πB) t * f t := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring
          _ = ∑ t : B, πB t * f t :=
              Finset.sum_congr rfl fun t _ => by rw [congrFun hQπB t]
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, sub_self]
    intro s
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (hπB_pos t).le (sub_nonneg.mpr (hf_le t))).mp hdot_eq s (Finset.mem_univ s)
    linarith [(mul_eq_zero.mp hterm).resolve_left (hπB_pos s).ne']
  -- Equality forces C to be closed backwards along positive transitions in B.
  have hC_back_closed : ∀ (s t : Fin n), s ∈ B → (∀ a : Fin k → Bool,
      ∀ b : Fin k → Bool, (t, b) ∈ C → 0 < M.trans s t →
      vwIsAtom nodes stateVal k s a = true → vwIsStep nodes k a b = true → (s, a) ∈ C) := by
    intro s t hsB a b htbC hst hat hstep
    have hdiff_zero :
        ∑ w : C, (M.trans s w.1.1 -
          ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C), P (s, a') w.1) *
            z w.1 = 0 := by
      have heq := hf_eq ⟨s, hsB⟩
      have hrew : f ⟨s, hsB⟩ =
          ∑ w : C, (∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
            P (s, a') w.1) * z w.1 := by
        calc f ⟨s, hsB⟩
            = ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
                ∑ w : C, P (s, a') w.1 * z w.1 :=
              Finset.sum_congr rfl fun a' ha' => hinv_C (s, a') (Finset.mem_filter.mp ha').2
          _ = ∑ w : C, ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
                P (s, a') w.1 * z w.1 := Finset.sum_comm
          _ = ∑ w : C, (∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
                P (s, a') w.1) * z w.1 :=
              Finset.sum_congr rfl fun w _ => (Finset.sum_mul _ _ _).symm
      have hQf : (Q *ᵥ f) ⟨s, hsB⟩ = ∑ w : C, M.trans s w.1.1 * z w.1 := by
        simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrixClass_apply, Matrix.of_apply, f]
        rw [hsum_C_split]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← hrew, ← hQf, heq, sub_self]
    have hnn_term : ∀ w : C, 0 ≤ (M.trans s w.1.1 -
        ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C), P (s, a') w.1) * z w.1 :=
      fun w => mul_nonneg (sub_nonneg.mpr <|
        (Finset.sum_le_univ_sum_of_nonneg fun a' => hPnn (s, a') w.1).trans
          (vwProdMat_colSum_atom_le M nodes stateVal k hvalid s w.1.1 w.1.2)) (hzC_pos w).le
    have hterm_w := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hnn_term w).mp
      hdiff_zero ⟨(t, b), htbC⟩ (Finset.mem_univ _)
    have hsum_eq : ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
        P (s, a') (t, b) = M.trans s t := by
      linarith [(mul_eq_zero.mp hterm_w).resolve_right (hzC_pos ⟨(t, b), htbC⟩).ne']
    have hex : ∃ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
        0 < P (s, a') (t, b) := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ a' ∈ Finset.univ.filter (fun a' : Fin k → Bool => (s, a') ∈ C),
          P (s, a') (t, b) ≤ 0 := Finset.sum_nonpos fun a' ha' => hno a' ha'
      linarith
    obtain ⟨a', ha'C, hPa'⟩ := hex
    rw [show P = vwProdMat M nodes stateVal k from rfl, vwProdMat_apply] at hPa'
    split_ifs at hPa' with hcond
    · have hiff := vwIsAtom_and_vwIsStep_iff_eq_prevAtom nodes stateVal k hvalid s
      have heq1 := (hiff a b).mp ⟨hat, hstep⟩
      have heq2 := (hiff a' b).mp ⟨hcond.1, hcond.2.2⟩
      rw [heq1.trans heq2.symm]
      exact (Finset.mem_filter.mp ha'C).2
    · exact False.elim (lt_irrefl 0 hPa')
  -- Step 5: Shift-invariant event E_C has probability 1 on B by the BSCC 0-1 law, forcing f s = 1.
  let EC : Set (ℕ → Fin n) := {π | ∃ m : ℕ, ∀ t ≥ m, (π t, vwTruthAt nodes M k π t) ∈ C}
  have hEC_meas : MeasurableSet EC := by
    have hrew : EC = ⋃ m : ℕ, ⋂ d : ℕ, (fun π => DTMC.suffixPath π (m + d)) ⁻¹'
        ⋃ u ∈ (Finset.univ.filter (· ∈ C)),
          {π' : ℕ → Fin n | π' 0 = u.1 ∧ vwTruthAt nodes M k π' 0 = u.2} := by
      ext π
      simp only [EC, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have htr_suf : ∀ r : ℕ, vwTruthAt nodes M k (DTMC.suffixPath π r) 0 =
          vwTruthAt nodes M k π r := fun r => vwTruthAt_suffixPath nodes M k π r
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, fun d => ⟨(π (m + d), vwTruthAt nodes M k π (m + d)), hm (m + d) (by omega),
          by simp [DTMC.suffixPath_apply], htr_suf (m + d)⟩⟩
      · rintro ⟨m, hm⟩
        refine ⟨m, fun t ht => ?_⟩
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨u, huC, hu1, hu2⟩ := hm d
        rw [htr_suf (m + d)] at hu2
        have hu1' : π (m + d) = u.1 := by simpa [DTMC.suffixPath_apply] using hu1
        rw [hu1', hu2]; exact huC
    rw [hrew]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun d =>
      (DTMC.measurable_suffixPath (m + d)) ?_
    exact Finset.measurableSet_biUnion _ fun u _ => by
      have h1 : MeasurableSet {π' : ℕ → Fin n | π' 0 = u.1} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      exact h1.inter (measurableSet_vwTruthAt_eq nodes M k u.2)
  have hEC_inv : DTMC.shiftPath ⁻¹' EC = EC := by
    ext π
    simp only [Set.mem_preimage, EC, Set.mem_ofPred_eq, DTMC.shiftPath_apply, vwTruthAt_shift]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m + 1, fun t ht => ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
      have hrew : m + 1 + r = (m + r) + 1 := by omega
      rw [hrew]
      exact hm (m + r) (by omega)
    · rintro ⟨m, hm⟩
      exact ⟨m, fun t ht => hm (t + 1) (by omega)⟩
  have hEC_prob1 : ∀ s ∈ B, M.prob s EC = 1 := by
    intro s hsB
    have hs_inBSCC : M.InBSCC s := hu₀_inBSCC.closed (hB_reach u₀.1 ⟨u₀.2, vwSCC_self P u₀⟩ s hsB)
    rcases prob_shiftInvariant_eq_zero_or_one_of_inBSCC M hs_inBSCC hEC_meas hEC_inv with h0 | h1
    · exfalso
      obtain ⟨a, haC⟩ := hsB
      have hpos : 0 < z (s, a) := hzC_pos ⟨(s, a), haC⟩
      have hle : M.pathMeasure s ({π | vwTruthAt nodes M k π 0 = a} ∩ M.ValidPaths s) ≤
          M.pathMeasure s EC := by
        have hsub : ({π | vwTruthAt nodes M k π 0 = a} ∩ M.ValidPaths s) \ EC ⊆
            {π | ¬ (π ∈ M.ValidPaths s → vwTruthAt nodes M k π 0 = a →
              ∀ t, (π t, vwTruthAt nodes M k π t) ∈ C)} := by
          intro π ⟨⟨ha0, hval⟩, hnotEC⟩ hall
          exact hnotEC ⟨0, fun t _ => hall hval ha0 t⟩
        have hdiff0 : M.pathMeasure s (({π | vwTruthAt nodes M k π 0 = a} ∩ M.ValidPaths s) \ EC) =
            0 := measure_mono_null hsub (ae_iff.mp (hstay_C (s, a) haC))
        have hsplit := measure_inter_add_sdiff (μ := M.pathMeasure s)
          ({π | vwTruthAt nodes M k π 0 = a} ∩ M.ValidPaths s) hEC_meas
        rw [hdiff0, add_zero] at hsplit
        rw [← hsplit]
        exact measure_mono Set.inter_subset_right
      have hle_real : z (s, a) ≤ M.prob s EC := by
        change vwProbVec M nodes k (s, a) ≤ M.prob s EC
        rw [vwProbVec_eq, ← M.prob_inter_validPaths, DTMC.prob_eq_toReal, DTMC.prob_eq_toReal]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hle
      linarith
    · exact h1
  refine ⟨hu₀_inBSCC, fun s hsB => ?_⟩
  have hEC_sub : EC ∩ M.ValidPaths s ⊆
      ⋃ a ∈ (Finset.univ.filter (fun a : Fin k → Bool => (s, a) ∈ C)),
        {π | vwTruthAt nodes M k π 0 = a} := by
    intro π ⟨⟨m, hm⟩, hval⟩
    have hπ_inB : ∀ r : ℕ, π r ∈ B := by
      intro r
      induction r with
      | zero => rw [hval.1]; exact hsB
      | succ r ihr => exact hB_closed (π r) ihr (π (r + 1)) (hval.2 r)
    have hback : ∀ d (hd : d ≤ m), (π (m - d), vwTruthAt nodes M k π (m - d)) ∈ C := by
      intro d hd
      induction d with
      | zero => simpa using hm m le_rfl
      | succ d ihd =>
        have hnext : (π (m - (d + 1) + 1), vwTruthAt nodes M k π (m - (d + 1) + 1)) ∈ C := by
          have : m - (d + 1) + 1 = m - d := by omega
          rw [this]; exact ihd (by omega)
        exact hC_back_closed (π (m - (d + 1))) (π (m - (d + 1) + 1)) (hπ_inB _)
          (vwTruthAt nodes M k π (m - (d + 1))) (vwTruthAt nodes M k π (m - (d + 1) + 1))
          hnext (hval.2 _) (vwTruthAt_isAtom nodes M stateVal k hvalid hstate π _)
          (vwTruthAt_isStep nodes M k hvalid π _)
    have h0C : (s, vwTruthAt nodes M k π 0) ∈ C := by
      have := hback m le_rfl
      simpa [hval.1] using this
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨vwTruthAt nodes M k π 0, h0C, rfl⟩
  have hge1 : 1 ≤ ∑ a : Fin k → Bool, if (s, a) ∈ C then z (s, a) else 0 := by
    have hdisj : ((Finset.univ.filter (fun a : Fin k → Bool => (s, a) ∈ C) :
        Finset (Fin k → Bool)) : Set (Fin k → Bool)).PairwiseDisjoint
        (fun a => {π : ℕ → Fin n | vwTruthAt nodes M k π 0 = a}) := by
      intro a₁ _ a₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro π h1 h2; exact hne (h1.symm.trans h2)
    have hmeas_sum : M.prob s (⋃ a ∈ (Finset.univ.filter (fun a : Fin k → Bool => (s, a) ∈ C)),
        {π | vwTruthAt nodes M k π 0 = a}) =
        ∑ a : Fin k → Bool, if (s, a) ∈ C then z (s, a) else 0 := by
      rw [DTMC.prob_eq_toReal,
        measure_biUnion_finset hdisj (fun a _ => measurableSet_vwTruthAt_eq nodes M k a),
        ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), Finset.sum_filter]
      simp only [z, vwProbVec_eq, DTMC.prob_eq_toReal]
    rw [← hmeas_sum, ← hEC_prob1 s hsB, ← M.prob_inter_validPaths]
    exact M.prob_mono s hEC_sub
  have hle1 : ∑ a : Fin k → Bool, (if (s, a) ∈ C then z (s, a) else 0) ≤ 1 := by
    rw [← vwProbVec_sum_eq_one M nodes k s]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    · exact le_rfl
    · exact vwProbVec_nonneg M nodes k (s, a)
  exact le_antisymm hle1 hge1

/-- Every state in `V_0` has zero probability (`vwProbVec M nodes k u = 0`). -/
theorem vwProbVec_eq_zero_of_mem_vZero
    (hvalid : ∀ j < k, (nodes.getD j (.stateAtom 0)).ValidAt nodes numAP j)
    (hstate : ∀ i < k, (nodes.getD i (.stateAtom 0)).isState = true →
      ∀ s : Fin n, stateVal i s = true ↔ (PCTLStarDAG.unfoldState nodes i).Sat M s)
    {u : Fin n × (Fin k → Bool)}
    (hu : u ∈ vwVZero (vwProdMat M nodes stateVal k) nodes) :
    vwProbVec M nodes k u = 0 := by
  classical
  let P := vwProdMat M nodes stateVal k
  let z := vwProbVec M nodes k
  have hPnn : ∀ a b, 0 ≤ P a b := vwProdMat_nonneg M nodes stateVal k
  rcases hu.2 with hsing | hnoreach
  · have hnotacc : ¬ vwAccSet nodes k (vwSCC P u) := fun hacc => hu.1 ⟨hsing, hacc⟩
    exact vwProbVec_eq_zero_of_singular_not_acc M nodes stateVal k hvalid hstate hsing hnotacc
      u (vwSCC_self P u)
  · let W : Set (Fin n × (Fin k → Bool)) :=
      {w | ¬ vwIsSingular P w ∧ ¬ ∃ v ∈ vwVRec P nodes, vwReach P w v}
    by_cases hsing : vwIsSingular P u
    · have hnotacc : ¬ vwAccSet nodes k (vwSCC P u) := fun hacc => hu.1 ⟨hsing, hacc⟩
      exact vwProbVec_eq_zero_of_singular_not_acc M nodes stateVal k hvalid hstate hsing hnotacc
        u (vwSCC_self P u)
    · have huW : u ∈ W := ⟨hsing, hnoreach⟩
      have hW_scc : ∀ a ∈ W, ∀ b,
          Relation.ReflTransGen (fun x y => 0 < P x y) a b →
          Relation.ReflTransGen (fun x y => 0 < P x y) b a → b ∈ W := by
        intro a ha b hab hba
        have hbC : b ∈ vwSCC P a := ⟨hab, hba⟩
        refine ⟨fun hs => ha.1 ((vwIsSingular_of_mem_vwSCC hbC).mp hs), ?_⟩
        rintro ⟨v, hv, hbv⟩
        exact ha.2 ⟨v, hv, hab.trans hbv⟩
      have hdet : ∀ a ∈ W,
          (@padSubmatrix _ ℝ _ _ _
            (fun v => Relation.ReflTransGen (fun x y => 0 < P x y) a v ∧
              Relation.ReflTransGen (fun x y => 0 < P x y) v a)
            (Classical.decPred _) (1 - P)).det ≠ 0 := by
        intro a ha
        have hmat :
            (@padSubmatrix _ ℝ _ _ _
              (fun v => Relation.ReflTransGen (fun x y => 0 < P x y) a v ∧
                Relation.ReflTransGen (fun x y => 0 < P x y) v a)
              (Classical.decPred _) (1 - P)) =
            (@padSubmatrix _ ℝ _ _ _ (fun v => v ∈ vwSCC P a) (Classical.decPred _) (1 - P)) := by
          ext i j
          have hstep : vwStep P = (fun x y => 0 < P x y) := rfl
          simp only [padSubmatrix_apply, vwSCC, vwReach, hstep, Set.mem_ofPred_eq]
          convert rfl
        rw [hmat]
        exact ha.1
      have hfix : ∀ a ∈ W, z a = ∑ v ∈ Finset.univ.filter (· ∈ W), P a v * z v := by
        intro a ha
        have hharm : z a = ∑ v, P a v * z v :=
          (congrFun (vwProdMat_mulVec_vwProbVec M nodes stateVal k hvalid hstate) a).symm
        rw [hharm]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvW => ?_
        by_cases hPav : 0 < P a v
        · have hv_noreach : ¬ ∃ w ∈ vwVRec P nodes, vwReach P v w := by
            rintro ⟨w, hw, hvw⟩
            exact ha.2 ⟨w, hw, Relation.ReflTransGen.head hPav hvw⟩
          have hv_sing : vwIsSingular P v := by
            by_contra hns
            exact hvW (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hns, hv_noreach⟩)
          have hv_notrec : v ∉ vwVRec P nodes := fun hvrec =>
            hv_noreach ⟨v, hvrec, Relation.ReflTransGen.refl⟩
          have hv_notacc : ¬ vwAccSet nodes k (vwSCC P v) := fun hacc => hv_notrec ⟨hv_sing, hacc⟩
          have hzv : z v = 0 :=
            vwProbVec_eq_zero_of_singular_not_acc M nodes stateVal k hvalid hstate hv_sing
              hv_notacc v (vwSCC_self P v)
          simp [hzv]
        · rw [le_antisymm (not_lt.mp hPav) (hPnn a v), zero_mul]
      exact mulVec_eq_zero_of_no_singular_scc P hPnn W hW_scc hdet z hfix u huW


end ProductSemantics

end Papers.arxiv_2306_05806
