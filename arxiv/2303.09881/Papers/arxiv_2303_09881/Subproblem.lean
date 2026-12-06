module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Kreimeier, Sebastian Pokutta, Andrea
   Walther, Zev Woodstock, "On a Frank-Wolfe Approach for Abs-smooth Functions",
   arXiv:2303.09881, https://arxiv.org/abs/2303.09881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09881.Defs

/-!
# Piecewise Linear Subproblem and Adapted Active Signature Method (`arXiv:2303.09881v2`)

Formalizes the polyhedral and linear-programming structure of the re-centered abs-linear ASFW
subproblem (Section 3), the Adapted Active Signature Method (Algorithm 3), finite termination
under strict descent, exact global optimality when `Δf(xBar; ·)` is convex, Lemma 3.1,
signature-domain trapping for abs-linear objectives, and a concrete counterexample showing that
one iteration of AASM does not suffice for first-order minimality (Section 3 of Kreimeier,
Pokutta, Walther, and Woodstock, *On a Frank-Wolfe Approach for Abs-smooth Functions*,
`arXiv:2303.09881v2`).

## Main declarations

- `Papers.arxiv_2303_09881.subproblemAbsLinearForm`,
  `Papers.arxiv_2303_09881.subproblemAbsLinearForm_eval`:
  re-centered abs-linear form `(R.absLinearizeForm xBar).recenter xBar α` representing the
  subproblem objective `v ↦ R.absLinearize xBar (α • (v - xBar))`.
- `Papers.arxiv_2303_09881.isConvexPolyhedron_closure_subproblem_signatureDomain_inter`,
  `Papers.arxiv_2303_09881.subproblem_eqOn_branchEvalAffine`,
  `Papers.arxiv_2303_09881.isMinOn_subproblem_closure_signatureDomain_inter_iff_branchEvalAffine`:
  polyhedrality of each AASM slice `closure P_σ ∩ C` and LP representability via the affine
  branch map `branchEvalAffine σ` (Section 3.1).
- `Papers.arxiv_2303_09881.exists_isMinOn_closure_subproblem_signatureDomain_inter`,
  `Papers.arxiv_2303_09881.exists_isOneStepAASMSol`:
  unregularized minimizer existence on compact `C` (Algorithm 3 (AASM), Line 3).
- `Papers.arxiv_2303_09881.strictDescent_signature_seq_injective_and_card_le`:
  strict-descent finite termination bound `m ≤ 3 ^ s` for Algorithm 3 (AASM).
- `Papers.arxiv_2303_09881.isASFWSubproblemSol_of_convexOn_isLocalMinOn`:
  exact global optimality of local subproblem minimizers when `R.absLinearize xBar` is convex.
- `Papers.arxiv_2303_09881.absLinearize_nonpos_of_isOneStepAASMSol`,
  `Papers.arxiv_2303_09881.genFrankWolfeGapAt_nonneg_of_isOneStepAASMSol`:
  Lemma 3.1.
- `Papers.arxiv_2303_09881.oneStepAASMSequence_mem_closure_initial_signatureDomain`,
  `Papers.arxiv_2303_09881.oneStepAASMSequence_not_isFirstOrderMinimal_of_disjoint_closure`,
  `Papers.arxiv_2303_09881.negAbsForm1D`,
  `Papers.arxiv_2303_09881.oneStepAASM_counterexample_negAbs1D`:
  signature-domain trapping for abs-linear objectives and concrete 1D counterexample to 1-step
  AASM convergence (Section 3.2).

## Source correspondence

Corresponds to `arXiv:2303.09881v2`:
- Section 3.1 (Algorithm 3 (AASM)): `subproblemAbsLinearForm`,
  `isConvexPolyhedron_closure_subproblem_signatureDomain_inter`,
  `subproblem_eqOn_branchEvalAffine`,
  `exists_isMinOn_closure_subproblem_signatureDomain_inter`, `exists_isOneStepAASMSol`,
  `strictDescent_signature_seq_injective_and_card_le`,
  `isASFWSubproblemSol_of_convexOn_isLocalMinOn`.
- Lemma 3.1 (Section 3.2): `absLinearize_nonpos_of_isOneStepAASMSol`,
  `genFrankWolfeGapAt_nonneg_of_isOneStepAASMSol`.
- Section 3.2:
  `oneStepAASMSequence_mem_closure_initial_signatureDomain`,
  `oneStepAASMSequence_not_isFirstOrderMinimal_of_disjoint_closure`,
  `negAbsForm1D`, `oneStepAASM_counterexample_negAbs1D`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2303_09881

open PaperLib.Optimization PaperLib.Optimization.AbsSmoothForm

/-! ### Section 3.1: Polyhedrality, LP representation, termination, and convexity of AASM -/

section AASMTheory

variable {d n s : ℕ}

/-- Re-centered abs-linear form `(R.absLinearizeForm xBar).recenter xBar α` representing the
piecewise linear ASFW subproblem objective `v ↦ R.absLinearize xBar (α • (v - xBar))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def subproblemAbsLinearForm (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) : AbsLinearForm n s :=
  (R.absLinearizeForm xBar).recenter xBar α

/-- Definitional unfolding lemma for `subproblemAbsLinearForm`. -/
theorem subproblemAbsLinearForm_def (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    subproblemAbsLinearForm R xBar α = (R.absLinearizeForm xBar).recenter xBar α :=
  rfl

/-- Scalar evaluation of `subproblemAbsLinearForm R xBar α` at `v` equals
`R.absLinearize xBar (α • (v - xBar))`. -/
@[simp]
theorem subproblemAbsLinearForm_eval (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (subproblemAbsLinearForm R xBar α).eval v = R.absLinearize xBar (α • (v - xBar)) := by
  rw [subproblemAbsLinearForm_def, AbsLinearForm.eval_recenter, ← R.absLinearize_def]

/-- Switching vector of `subproblemAbsLinearForm R xBar α` at `v`. -/
@[simp]
theorem subproblemAbsLinearForm_switchVec (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (subproblemAbsLinearForm R xBar α).switchVec v =
      (R.absLinearizeForm xBar).switchVec (α • (v - xBar)) := by
  rw [subproblemAbsLinearForm_def, AbsLinearForm.switchVec_recenter]

/-- Signature of `subproblemAbsLinearForm R xBar α` at `v`. -/
@[simp]
theorem subproblemAbsLinearForm_signature (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (subproblemAbsLinearForm R xBar α).signature v =
      (R.absLinearizeForm xBar).signature (α • (v - xBar)) := by
  rw [subproblemAbsLinearForm_def, AbsLinearForm.signature_recenter]

/-- When `C` is a convex polyhedron, every AASM slice
`closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C` is a convex polyhedron
(Section 3.1, lines 1074–1078). -/
theorem isConvexPolyhedron_closure_subproblem_signatureDomain_inter
    (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (σ : Fin s → SignValue) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : TauCeti.IsConvexPolyhedron C) :
    TauCeti.IsConvexPolyhedron
      (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) :=
  ((subproblemAbsLinearForm R xBar α).isConvexPolyhedron_closure_signatureDomain σ).inter hC

/-- On each closed signature slice `closure P_σ ∩ C`, the subproblem objective
`v ↦ R.absLinearize xBar (α • (v - xBar))` coincides with the continuous affine functional
`(subproblemAbsLinearForm R xBar α).branchEvalAffine σ` (LP representability, lines 1083–1084). -/
theorem subproblem_eqOn_branchEvalAffine (R : AbsSmoothForm d n s)
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) (σ : Fin s → SignValue)
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set.EqOn (fun v ↦ R.absLinearize xBar (α • (v - xBar)))
      ((subproblemAbsLinearForm R xBar α).branchEvalAffine σ)
      (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) := by
  intro v hv
  dsimp only
  rw [← subproblemAbsLinearForm_eval R xBar α v]
  exact (subproblemAbsLinearForm R xBar α).eval_eq_branchEval_of_mem_closure hv.1

/-- Minimizing `v ↦ R.absLinearize xBar (α • (v - xBar))` over `closure P_σ ∩ C` is equivalent to
minimizing the affine functional `(subproblemAbsLinearForm R xBar α).branchEvalAffine σ` over
`closure P_σ ∩ C` (Line 3 of Algorithm 3 (AASM)). -/
theorem isMinOn_subproblem_closure_signatureDomain_inter_iff_branchEvalAffine
    (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (σ : Fin s → SignValue) (C : Set (EuclideanSpace ℝ (Fin n)))
    {vStar : EuclideanSpace ℝ (Fin n)}
    (hvStar : vStar ∈ closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) :
    IsMinOn (fun v ↦ R.absLinearize xBar (α • (v - xBar)))
        (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) vStar ↔
      IsMinOn ((subproblemAbsLinearForm R xBar α).branchEvalAffine σ)
        (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) vStar := by
  have heq := subproblem_eqOn_branchEvalAffine R xBar α σ C
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun w hw ↦ ?_
  have h1 := heq hvStar
  have h2 := heq hw
  dsimp only at h1 h2
  rw [h1, h2]

/-- Existence of an unregularized AASM subproblem minimizer on every nonempty slice
`closure P_σ ∩ C` when `C` is compact (Algorithm 3 (AASM), Line 3). -/
theorem exists_isMinOn_closure_subproblem_signatureDomain_inter
    (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (σ : Fin s → SignValue) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hne : (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C).Nonempty) :
    ∃ vStar ∈ closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C,
      IsMinOn (fun v ↦ R.absLinearize xBar (α • (v - xBar)))
        (closure ((subproblemAbsLinearForm R xBar α).signatureDomain σ) ∩ C) vStar := by
  obtain ⟨vStar, hvStar, hmin⟩ :=
    (subproblemAbsLinearForm R xBar α).exists_isMinOn_closure_signatureDomain_inter σ hC hne
  refine ⟨vStar, hvStar, ?_⟩
  rw [isMinOn_iff] at hmin ⊢
  intro w hw
  simpa only [subproblemAbsLinearForm_eval] using hmin w hw

/-- Existence of a one-step AASM solution `IsOneStepAASMSol R C xBar α v₁` whenever `C` is compact
and `xBar ∈ C`. -/
theorem exists_isOneStepAASMSol (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ C) (α : ℝ) :
    ∃ v₁ : EuclideanSpace ℝ (Fin n), IsOneStepAASMSol R C xBar α v₁ := by
  let A := subproblemAbsLinearForm R xBar α
  have hne : (closure (A.signatureDomain (A.signature xBar)) ∩ C).Nonempty :=
    ⟨xBar, mem_initial_aasm_slice_self R hxBar α⟩
  obtain ⟨v₁, hv₁, hmin⟩ :=
    exists_isMinOn_closure_subproblem_signatureDomain_inter R xBar α (A.signature xBar) hC hne
  refine ⟨v₁, ?_⟩
  rw [isOneStepAASMSol_def]
  exact ⟨hv₁, fun w hw ↦ hmin hw⟩

private lemma strictAnti_of_succ_lt {m : ℕ} {g : Fin m → ℝ}
    (hsucc : ∀ (k : ℕ) (hk : k + 1 < m), g ⟨k + 1, hk⟩ < g ⟨k, Nat.lt_of_succ_lt hk⟩) :
    StrictAnti g := by
  have hdiff : ∀ (d i : ℕ) (h : i + (d + 1) < m),
      g ⟨i + (d + 1), h⟩ < g ⟨i, by omega⟩ := by
    intro d
    induction d with
    | zero =>
        intro i h
        exact hsucc i h
    | succ d ih =>
        intro i h
        have hstep := hsucc (i + (d + 1)) (by omega)
        have hprev := ih i (by omega)
        exact lt_trans hstep hprev
  intro i j hij
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hij' : i < j := hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij'
  exact hdiff d i hj

/-- **Finite termination of AASM under strict descent** (Algorithm 3, Section 3.1): along any
sequence of active signatures `σ : Fin m → (Fin s → SignValue)` whose subdomain minimum values
strictly decrease at each step, all visited signatures are distinct (`Function.Injective σ`) and the
iteration count satisfies `m ≤ 3 ^ s`. -/
theorem strictDescent_signature_seq_injective_and_card_le
    (R : AbsSmoothForm d n s) (C : Set (EuclideanSpace ℝ (Fin n)))
    (xBar : EuclideanSpace ℝ (Fin n)) (α : ℝ) {m : ℕ}
    (σ : Fin m → (Fin s → SignValue)) (v : Fin m → EuclideanSpace ℝ (Fin n))
    (hmem : ∀ k : Fin m,
      v k ∈ closure ((subproblemAbsLinearForm R xBar α).signatureDomain (σ k)) ∩ C)
    (hmin : ∀ k : Fin m,
      IsMinOn (fun w ↦ R.absLinearize xBar (α • (w - xBar)))
        (closure ((subproblemAbsLinearForm R xBar α).signatureDomain (σ k)) ∩ C) (v k))
    (hdesc : ∀ (k : ℕ) (hk : k + 1 < m),
      R.absLinearize xBar (α • (v ⟨k + 1, hk⟩ - xBar)) <
        R.absLinearize xBar (α • (v ⟨k, Nat.lt_of_succ_lt hk⟩ - xBar))) :
    Function.Injective σ ∧ m ≤ 3 ^ s := by
  have hanti : StrictAnti (fun k : Fin m ↦ R.absLinearize xBar (α • (v k - xBar))) :=
    strictAnti_of_succ_lt hdesc
  have hinj : Function.Injective σ := by
    intro i j hσ
    by_contra hne
    have hval : R.absLinearize xBar (α • (v i - xBar)) =
        R.absLinearize xBar (α • (v j - xBar)) := by
      have hvi : v i ∈ closure ((subproblemAbsLinearForm R xBar α).signatureDomain (σ j)) ∩ C := by
        rw [← hσ]
        exact hmem i
      have hvj : v j ∈ closure ((subproblemAbsLinearForm R xBar α).signatureDomain (σ i)) ∩ C := by
        rw [hσ]
        exact hmem j
      exact le_antisymm (hmin i hvj) (hmin j hvi)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ne_of_gt (hanti hij) hval
    · exact hne rfl
    · exact ne_of_lt (hanti hji) hval
  refine ⟨hinj, ?_⟩
  calc
    m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card (Fin s → SignValue) := Fintype.card_le_of_injective σ hinj
    _ = 3 ^ s := PaperLib.Optimization.card_signValue_vec s

/-- When `R.absLinearize xBar` is convex on `Set.univ`, the re-centered subproblem objective
`v ↦ R.absLinearize xBar (α • (v - xBar))` is convex on `Set.univ`. -/
theorem convexOn_subproblem_of_convexOn_absLinearize
    (R : AbsSmoothForm d n s) (xBar : EuclideanSpace ℝ (Fin n))
    (hconv : ConvexOn ℝ Set.univ (R.absLinearize xBar)) (α : ℝ) :
    ConvexOn ℝ Set.univ (fun v ↦ R.absLinearize xBar (α • (v - xBar))) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have harg : α • ((a • v + b • w) - xBar) =
      a • (α • (v - xBar)) + b • (α • (w - xBar)) := by
    have hx : (a + b) • xBar = xBar := by rw [hab, one_smul]
    calc
      α • ((a • v + b • w) - xBar) = α • ((a • v + b • w) - (a + b) • xBar) := by rw [hx]
      _ = α • (a • (v - xBar) + b • (w - xBar)) := by
            congr 1
            simp only [add_smul, smul_sub]
            abel
      _ = a • (α • (v - xBar)) + b • (α • (w - xBar)) := by
            simp only [smul_add, smul_comm α]
  rw [harg]
  exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- **Exact global optimality of AASM under subproblem convexity** (Section 3.1):
if `C` is convex, `R.absLinearize xBar` is convex on `Set.univ`, and `vStar ∈ C` is a local
minimizer on `C` of `v ↦ R.absLinearize xBar (α • (v - xBar))` (as returned upon termination of
Algorithm 3 (AASM)), then `vStar` globally solves the ASFW subproblem
`IsASFWSubproblemSol R C xBar α vStar`. -/
theorem isASFWSubproblemSol_of_convexOn_isLocalMinOn
    (R : AbsSmoothForm d n s) {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {xBar vStar : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (R.absLinearize xBar)) (α : ℝ)
    (hvStar : vStar ∈ C)
    (hloc : IsLocalMinOn (fun v ↦ R.absLinearize xBar (α • (v - xBar))) C vStar) :
    IsASFWSubproblemSol R C xBar α vStar := by
  rw [isASFWSubproblemSol_def]
  refine ⟨hvStar, fun w hw ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ R.absLinearize xBar (α • (v - xBar))
  have hψ_conv : ConvexOn ℝ Set.univ ψ :=
    convexOn_subproblem_of_convexOn_absLinearize R xBar hconv α
  have hcont_seg : Continuous (fun t : ℝ ↦ (1 - t) • vStar + t • w) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have ht0 : Filter.Tendsto (fun t : ℝ ↦ (1 - t) • vStar + t • w) (nhds 0) (nhds vStar) := by
    convert hcont_seg.continuousAt.tendsto using 2
    simp
  have hev_nhds : ∀ᶠ t : ℝ in nhds 0,
      (1 - t) • vStar + t • w ∈ {y | ψ vStar ≤ ψ y} ∪ Cᶜ := by
    have hmem_nhds : {y | ψ vStar ≤ ψ y} ∪ Cᶜ ∈ nhds vStar := by
      rw [IsLocalMinOn, IsMinFilter, Filter.Eventually, mem_nhdsWithin] at hloc
      obtain ⟨U, hU_open, hvU, hsub⟩ := hloc
      refine Filter.mem_of_superset (hU_open.mem_nhds hvU) fun y hyU ↦ ?_
      by_cases hyC : y ∈ C
      · exact Or.inl (hsub ⟨hyU, hyC⟩)
      · exact Or.inr hyC
    exact ht0 hmem_nhds
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  let t : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ0)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0)
  let y : EuclideanSpace ℝ (Fin n) := (1 - t) • vStar + t • w
  have hyC : y ∈ C := hC hvStar hw (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  have hy_le : ψ vStar ≤ ψ y := by
    rcases hδ ht_dist with h1 | h2
    · exact h1
    · exact absurd hyC h2
  have hconv_y : ψ y ≤ (1 - t) * ψ vStar + t * ψ w := by
    simpa [y, smul_eq_mul] using
      hψ_conv.2 (Set.mem_univ vStar) (Set.mem_univ w)
        (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  have ht_mul : t * ψ vStar ≤ t * ψ w := by linarith
  exact le_of_mul_le_mul_left ht_mul ht_pos

end AASMTheory

/-! ### Section 3.2: Lemma 3.1, signature trapping, and 1-step AASM counterexample -/

section OneStepAASM

variable {d n s : ℕ}

/-- **Lemma 3.1** (Section 3.2): if `xBar ∈ C` and `v₁` is the output of a
single iteration of Algorithm 3 (AASM) (`IsOneStepAASMSol R C xBar α v₁`), then
`R.absLinearize xBar (α • (v₁ - xBar)) ≤ 0`. -/
theorem absLinearize_nonpos_of_isOneStepAASMSol (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar v₁ : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ C) (α : ℝ) (hsol : IsOneStepAASMSol R C xBar α v₁) :
    R.absLinearize xBar (α • (v₁ - xBar)) ≤ 0 := by
  have h := ((isOneStepAASMSol_def R C xBar α v₁).mp hsol).2 xBar
    (mem_initial_aasm_slice_self R hxBar α)
  simp only [sub_self, smul_zero, R.absLinearize_zero] at h
  exact h

/-- Nonnegativity of the gap proxy `genFrankWolfeGapAt R xBar v₁ α` after one iteration of
Algorithm 3 (AASM) whenever `xBar ∈ C` and `0 < α` (Lemma 3.1). -/
theorem genFrankWolfeGapAt_nonneg_of_isOneStepAASMSol (R : AbsSmoothForm d n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} {xBar v₁ : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ C) {α : ℝ} (hα : 0 < α) (hsol : IsOneStepAASMSol R C xBar α v₁) :
    0 ≤ genFrankWolfeGapAt R xBar v₁ α := by
  rw [genFrankWolfeGapAt_def]
  exact div_nonneg (neg_nonneg.mpr (absLinearize_nonpos_of_isOneStepAASMSol R hxBar α hsol)) hα.le

/-- **Signature-domain trapping under 1-step AASM** (Section 3.2, lines 1131–1144): when an
abs-smooth form `R = AbsSmoothForm.ofAbsLinear d A` models an abs-linear form
`A : AbsLinearForm n s`, every iterate `x t` of a 1-step AASM sequence over a convex set `C`
remains trapped inside the closed convex initial signature slice
`closure (A.signatureDomain (A.signature (x 0))) ∩ C`. -/
theorem oneStepAASMSequence_mem_closure_initial_signatureDomain
    (d : ℕ) (A : AbsLinearForm n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1)
    (hsol : ∀ t : ℕ, IsOneStepAASMSol (ofAbsLinear d A) C (x t) (α t) (v t))
    (hupd : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) :
    ∀ t : ℕ, x t ∈ closure (A.signatureDomain (A.signature (x 0))) ∩ C
  | 0 => ⟨subset_closure (A.mem_signatureDomain_self (x 0)), hx0⟩
  | t + 1 => by
      have hxt := oneStepAASMSequence_mem_closure_initial_signatureDomain d A hC
        hx0 hα hsol hupd t
      obtain ⟨hα0, hα1⟩ := hα t
      have hvt_slice := ((isOneStepAASMSol_def (ofAbsLinear d A) C (x t) (α t) (v t)).mp (hsol t)).1
      have hstep : x (t + 1) = x t + α t • (v t - x t) := by
        rw [hupd t]
        simp only [sub_smul, one_smul, smul_sub]
        abel
      have hsub_dom :
          ((subproblemAbsLinearForm (ofAbsLinear d A) (x t) (α t)).signatureDomain
            ((subproblemAbsLinearForm (ofAbsLinear d A) (x t) (α t)).signature (x t))) =
          {w | x t + α t • (w - x t) ∈ A.signatureDomain (A.signature (x t))} := by
        ext w
        simp only [AbsLinearForm.mem_signatureDomain_iff, subproblemAbsLinearForm_signature,
          signature_absLinearizeForm_ofAbsLinear, sub_self, smul_zero, add_zero, Set.mem_ofPred_eq]
      have hcont_map : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ x t + α t • (w - x t)) :=
        continuous_const.add ((continuous_id.sub continuous_const).const_smul (α t))
      have hmem_xt : x (t + 1) ∈ closure (A.signatureDomain (A.signature (x t))) := by
        rw [hstep]
        have hv_cl :
            v t ∈ closure {w | x t + α t • (w - x t) ∈ A.signatureDomain (A.signature (x t))} := by
          rw [← hsub_dom]
          exact hvt_slice.1
        exact closure_mono (Set.image_subset_iff.mpr fun w hw ↦ hw)
          (image_closure_subset_closure_image hcont_map ⟨v t, hv_cl, rfl⟩)
      have htrap : closure (A.signatureDomain (A.signature (x t))) ⊆
          closure (A.signatureDomain (A.signature (x 0))) :=
        A.closure_signatureDomain_subset_of_mem_closure hxt.1
      refine ⟨htrap hmem_xt, ?_⟩
      rw [hupd t]
      exact hC hxt.2 hvt_slice.2 (sub_nonneg.mpr hα1) hα0.le (sub_add_cancel 1 (α t))

/-- **Failure of 1-step AASM when initial signature closure misses stationary points**
(Section 3.2, lines 1142–1144): under the setting of
`oneStepAASMSequence_mem_closure_initial_signatureDomain`, if
`closure (A.signatureDomain (A.signature (x 0))) ∩ C` contains no first-order minimal point of
`(ofAbsLinear d A).eval` over `C`, then no iterate `x t` is first-order minimal, and when `C` is
closed no cluster point of `(x t)` is first-order minimal either. -/
theorem oneStepAASMSequence_not_isFirstOrderMinimal_of_disjoint_closure
    (d : ℕ) (A : AbsLinearForm n s)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {α : ℕ → ℝ} {x v : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 ∈ C) (hα : ∀ t : ℕ, 0 < α t ∧ α t ≤ 1)
    (hsol : ∀ t : ℕ, IsOneStepAASMSol (ofAbsLinear d A) C (x t) (α t) (v t))
    (hupd : ∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t)
    (hdisj : ∀ y ∈ closure (A.signatureDomain (A.signature (x 0))) ∩ C,
      ¬ IsFirstOrderMinimal (ofAbsLinear d A).eval C y) :
    (∀ t : ℕ, ¬ IsFirstOrderMinimal (ofAbsLinear d A).eval C (x t)) ∧
      (IsClosed C → ∀ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
        StrictMono φ → Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xBar) →
        ¬ IsFirstOrderMinimal (ofAbsLinear d A).eval C xBar) := by
  have htrap := oneStepAASMSequence_mem_closure_initial_signatureDomain d A hC
    hx0 hα hsol hupd
  refine ⟨fun t ↦ hdisj (x t) (htrap t), fun hC_closed xBar φ hφ htend ↦ ?_⟩
  have hcl_slice : IsClosed (closure (A.signatureDomain (A.signature (x 0))) ∩ C) :=
    isClosed_closure.inter hC_closed
  have hxBar_mem : xBar ∈ closure (A.signatureDomain (A.signature (x 0))) ∩ C :=
    hcl_slice.mem_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ htrap (φ k))
  exact hdisj xBar hxBar_mem

/-- Concrete 1D abs-linear form representing `f(x) = -|x 0|` (`z_0 = x 0`, `z_1 = |z_0|`,
`y = -z_1`), used to instantiate the Section 3.2 counterexample showing that one iteration of
Algorithm 3 (AASM) does not suffice to reach a first-order minimal point. -/
@[nolint defsWithUnderscore]
noncomputable def negAbsForm1D : AbsLinearForm 1 2 where
  constSwitch := 0
  inputMat := Matrix.of ![![1], ![0]]
  linSwitch := 0
  absSwitch := Matrix.of ![![0, 0], ![1, 0]]
  constVal := 0
  linInput := 0
  linOut := WithLp.toLp 2 ![0, -1]
  linSwitch_strictLower i j _ := by simp
  absSwitch_strictLower i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

private lemma negAbsForm1D_switchVec (x : EuclideanSpace ℝ (Fin 1)) :
    negAbsForm1D.switchVec x 0 = x 0 ∧ negAbsForm1D.switchVec x 1 = |x 0| := by
  have hcSw : negAbsForm1D.constSwitch = 0 := rfl
  have hlinSw : negAbsForm1D.linSwitch = 0 := rfl
  have hZ00 : negAbsForm1D.inputMat 0 0 = 1 := rfl
  have hZ10 : negAbsForm1D.inputMat 1 0 = 0 := rfl
  have hL10 : negAbsForm1D.absSwitch 1 0 = 1 := rfl
  have h0 : negAbsForm1D.switchVec x 0 = x 0 := by
    rw [negAbsForm1D.switchVec_apply_lt x 0]
    simp [hcSw, hlinSw, hZ00, euclidMulVec_apply]
  have h1 : negAbsForm1D.switchVec x 1 = |x 0| := by
    rw [negAbsForm1D.switchVec_apply_lt x 1]
    simp [hcSw, hlinSw, hZ10, hL10, euclidMulVec_apply, Finset.sum_filter, h0]
  exact ⟨h0, h1⟩

private lemma negAbsForm1D_eval (x : EuclideanSpace ℝ (Fin 1)) :
    negAbsForm1D.eval x = -|x 0| := by
  have hcVal : negAbsForm1D.constVal = 0 := rfl
  have hlinIn : negAbsForm1D.linInput = 0 := rfl
  have hb0 : negAbsForm1D.linOut 0 = 0 := rfl
  have hb1 : negAbsForm1D.linOut 1 = -1 := rfl
  rw [negAbsForm1D.eval_def, hcVal, hlinIn, inner_zero_left, zero_add, zero_add,
    PiLp.inner_apply, Fin.sum_univ_two]
  obtain ⟨h0, h1⟩ := negAbsForm1D_switchVec x
  simp [hb0, hb1, h0, h1]

private lemma negAbsForm1D_signatureDomain_zero :
    negAbsForm1D.signatureDomain (negAbsForm1D.signature 0) = {0} := by
  ext y
  rw [negAbsForm1D.mem_signatureDomain_iff, Set.mem_singleton_iff]
  constructor
  · intro hsig
    have h0 := congrFun hsig 0
    rw [negAbsForm1D.signature_apply, negAbsForm1D.signature_apply,
      (negAbsForm1D_switchVec y).1, (negAbsForm1D_switchVec 0).1] at h0
    simp only [PiLp.zero_apply, SignValue.ofReal_zero, SignValue.ofReal_eq_zero_iff] at h0
    ext i
    fin_cases i
    exact h0
  · rintro rfl
    rfl

/-- **Concrete counterexample to 1-step AASM convergence** (Section 3.2, lines 1128–1177):
for `R := AbsSmoothForm.ofAbsLinear 2 negAbsForm1D` (`R.eval x = -|x 0|`) over the nonempty
compact convex ball `C = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1`, initialized at
`x 0 = 0 ∈ C` with open-loop step sizes `α t = 1 / Real.sqrt (1 + (t : ℝ))`:
1. `C` is nonempty, compact, and convex, and `R.eval x = -|x 0|` for all `x`;
2. `closure (negAbsForm1D.signatureDomain (negAbsForm1D.signature 0)) ∩ C = {0}`;
3. every 1-step AASM sequence starting at `x 0 = 0` satisfies `x t = 0` and `v t = 0` for all `t`,
   with subproblem gap proxy `genFrankWolfeGapAt R (x t) (v t) (α t) = 0` for all `t`
   (converging to `0`), yet `0` is not first-order minimal for `R.eval` over `C`
   (`¬ IsFirstOrderMinimal R.eval C 0`). -/
theorem oneStepAASM_counterexample_negAbs1D :
    let R : AbsSmoothForm 2 1 2 := ofAbsLinear 2 negAbsForm1D
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let α : ℕ → ℝ := fun t ↦ 1 / Real.sqrt (1 + (t : ℝ))
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), R.eval x = -|x 0|) ∧
      closure (negAbsForm1D.signatureDomain (negAbsForm1D.signature 0)) ∩ C = {0} ∧
      (∀ x v : ℕ → EuclideanSpace ℝ (Fin 1),
        x 0 ∈ C →
        (∀ t : ℕ, 0 < α t ∧ α t ≤ 1) →
        (∀ t : ℕ, IsOneStepAASMSol R C (x t) (α t) (v t)) →
        (∀ t : ℕ, x (t + 1) = (1 - α t) • x t + α t • v t) →
        x 0 = 0 →
        (∀ t : ℕ, x t = 0 ∧ v t = 0 ∧ genFrankWolfeGapAt R (x t) (v t) (α t) = 0) ∧
        ¬ IsFirstOrderMinimal R.eval C 0) := by
  dsimp only
  let R : AbsSmoothForm 2 1 2 := ofAbsLinear 2 negAbsForm1D
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hC_ne : C.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  have hC_cpt : IsCompact C := isCompact_closedBall 0 1
  have hC_conv : Convex ℝ C := convex_closedBall 0 1
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := Metric.mem_closedBall_self zero_le_one
  have heval_eq : ∀ x : EuclideanSpace ℝ (Fin 1), R.eval x = -|x 0| := by
    intro x
    change (ofAbsLinear 2 negAbsForm1D).eval x = -|x 0|
    rw [eval_ofAbsLinear_apply, negAbsForm1D_eval]
  have hslice_eq :
      closure (negAbsForm1D.signatureDomain (negAbsForm1D.signature 0)) ∩ C = {0} := by
    rw [negAbsForm1D_signatureDomain_zero, closure_singleton]
    exact Set.singleton_inter_of_mem h0C
  have hnot_fom : ¬ IsFirstOrderMinimal R.eval C 0 := by
    rw [isFirstOrderMinimal_def]
    push Not
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hwC : w ∈ C := by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp [w]
    refine ⟨w, hwC, ?_⟩
    have htend_neg1 : Filter.Tendsto
        (fun τ : ℝ ↦ (R.eval (0 + τ • (w - 0)) - R.eval 0) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
      have hev : ∀ᶠ τ : ℝ in nhdsWithin 0 (Set.Ioi 0),
          (R.eval (0 + τ • (w - 0)) - R.eval 0) / τ = -1 := by
        filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
        have heval : R.eval (0 + τ • (w - 0)) = -τ := by
          rw [heval_eq]
          simp [w, abs_of_pos hτ]
        have heval0 : R.eval 0 = 0 := by
          rw [heval_eq]
          simp
        rw [heval, heval0, sub_zero, neg_div, div_self hτ.ne']
      exact Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm) tendsto_const_nhds
    have hdir : rightDirectionalDeriv R.eval 0 (w - 0) = -1 :=
      rightDirectionalDeriv_eq_of_tendsto htend_neg1
    rw [hdir]
    norm_num
  refine ⟨hC_ne, hC_cpt, hC_conv, heval_eq, hslice_eq,
    fun x v hx0C hα hsol hupd hx0 ↦ ?_⟩
  have htrap := oneStepAASMSequence_mem_closure_initial_signatureDomain 2 negAbsForm1D
    hC_conv hx0C hα hsol hupd
  have hxt0 : ∀ t : ℕ, x t = 0 := by
    intro t
    have hmem := htrap t
    rw [hx0, hslice_eq, Set.mem_singleton_iff] at hmem
    exact hmem
  have hvt0 : ∀ t : ℕ, v t = 0 := by
    intro t
    have hα0 : 0 < 1 / Real.sqrt (1 + (t : ℝ)) := by positivity
    have h0_eq : (0 : EuclideanSpace ℝ (Fin 1)) =
        (1 - 1 / Real.sqrt (1 + (t : ℝ))) • 0 + (1 / Real.sqrt (1 + (t : ℝ))) • v t := by
      calc
        (0 : EuclideanSpace ℝ (Fin 1)) = x (t + 1) := (hxt0 (t + 1)).symm
        _ = (1 - 1 / Real.sqrt (1 + (t : ℝ))) • x t +
              (1 / Real.sqrt (1 + (t : ℝ))) • v t := hupd t
        _ = (1 - 1 / Real.sqrt (1 + (t : ℝ))) • 0 +
              (1 / Real.sqrt (1 + (t : ℝ))) • v t := by rw [hxt0 t]
    simp only [smul_zero, zero_add] at h0_eq
    exact (smul_eq_zero.mp h0_eq.symm).resolve_left hα0.ne'
  refine ⟨fun t ↦ ⟨hxt0 t, hvt0 t, ?_⟩, hnot_fom⟩
  rw [hxt0 t, hvt0 t]
  exact genFrankWolfeGapAt_self R 0 _

end OneStepAASM

end Papers.arxiv_2303_09881
