module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Papers.arxiv_2312_01982.DecoratedStability
public import Papers.arxiv_2312_01982.GraphAlgorithm
public import Papers.arxiv_2312_01982.MetricFields
public import Papers.arxiv_2312_01982.PersistenceSlice
public import Papers.arxiv_2312_01982.ReebSpace

/-!
# Barcode Decorations, Stability, Point-Codomain Collapse, and Graph Decorations

This module formalizes barcode decorations $B_{f, k}^{\lambda, c}$ on Reeb spaces, their
Gromov–Hausdorff stability (Theorem 22), point-codomain collapse to classical Vietoris–Rips
persistent homology stability (Remark 23), discrete graph filtration/barcode decorations
$D_g$ and $B_{g, k}^{\lambda, c}$, and a joint $[0, 1]$ stability benchmark from Curry, Mio,
Needham, Okutan, and Russold, *Stability and Approximations for Decorated Reeb Spaces*
(`arXiv:2312.01982`), in Lean with standard axioms.

## Main declarations

- `barcodeDecoration`, `barcodeDecoration_eq_sliceBarcode`,
  `isFieldCorrespondence_barcodeDecoration`, `fieldGHDist_barcodeDecoration_le`: barcode decoration
  $B_{f, k}^{\lambda, c}$ and its Gromov–Hausdorff stability.
- `reebRadius_eq_zero_of_subsingleton`, `hasLEConnectivity_zero_of_subsingleton`,
  `instSubsingletonReebSpace_of_subsingleton`, `instUniqueReebSpace_of_subsingleton`,
  `fullVRFiltration`, `barcodeDecoration_eq_of_subsingleton`,
  `fieldGHDist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton`,
  `edist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton`, `edist_fullVRPH_le_two_mul_ghDist`:
  point-codomain collapse and classical Vietoris–Rips persistent homology stability.
- `graphFiltrationDecoration`, `graphBarcodeDecoration`: discrete graph counterparts $D_g$ and
  $B_{g, k}^{\lambda, c}$ on `GraphReebSpace G hG g`.
- `unitInterval_shiftedLinearField_benchmark`: joint non-vacuity benchmark on $[0, 1]$.

## Source correspondence

In `socg_submission.tex` (`arXiv:2312.01982`):
- Section 2.4, Definition 8 & Remark 9 (, lines 332–345, 494):
  `barcodeDecoration`, `barcodeDecoration_reebQuotientMap`, `barcodeDecoration_eq_sliceBarcode`.
- Section 3.3, Theorem 22 & Remark 23 (, lines 496–509):
  `isFieldCorrespondence_barcodeDecoration`, `fieldGHDist_barcodeDecoration_le`,
  `reebRadius_eq_zero_of_subsingleton`, `instUniqueReebSpace_of_subsingleton`, `fullVRFiltration`,
  `barcodeDecoration_eq_of_subsingleton`,
  `edist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton`.
- Section 4 introduction (lines 518): `graphFiltrationDecoration`, `graphBarcodeDecoration`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Filter Function Set Topology
open scoped NNReal ENNReal

universe u v v₁ w₁

namespace Papers.arxiv_2312_01982

attribute [local instance] MetricField.instMetricSpace
/-! ### Barcode Decoration, Stability, and Point-Codomain Vietoris–Rips Reduction -/

section BarcodeDecorationStability

section GeneralCodomain

variable (C : Type v₁) [Category.{w₁} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (coeff : C) (k : ℕ)

/-- The barcode decoration $B_{f, k}^{\lambda, c} : R_f \to \mathrm{PersistenceModule1D}\ C$
assigning to $[x] \in R_f$ the degree-$k$ persistent singular homology of
`oneParamVRSublevelFiltration (reebRadius f x) lam c`. -/
noncomputable def barcodeDecoration {X : Type u} [PseudoMetricSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (lam c : ℝ≥0) : ReebSpace f → PersistenceModule1D C :=
  Quotient.lift
    (fun x : X ↦
      oneParamVRSublevelFiltration (reebRadius f x) lam c ⋙ simplicialPHFunctor C coeff k)
    fun x x' h ↦ by
      have hrad : reebRadius f x = reebRadius f x' :=
        funext fun y ↦ reebRadius_congr_of_pseudoMetric f (Quotient.sound h) rfl
      rw [hrad]

@[simp, grind =] theorem barcodeDecoration_reebQuotientMap {X : Type u} [PseudoMetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (lam c : ℝ≥0) (x : X) :
    barcodeDecoration C coeff k f lam c (reebQuotientMap f x) =
      oneParamVRSublevelFiltration (reebRadius f x) lam c ⋙ simplicialPHFunctor C coeff k := rfl

/-- Definitional identification (`rfl`) of `barcodeDecoration` on `[x]` with the $(\lambda, c)$
slice of the 2-parameter persistent homology of `twoParamVRFiltration (reebRadius f x)`. -/
theorem barcodeDecoration_eq_sliceBarcode {X : Type u} [PseudoMetricSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    (f : C(X, M)) (lam c : ℝ≥0) (x : X) :
    barcodeDecoration C coeff k f lam c (reebQuotientMap f x) =
      sliceBarcode (twoParamPH C coeff k (twoParamVRFiltration (reebRadius f x))) lam c := rfl

section BarcodeStabilityTheorems

variable {X Y : Type u}
  [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
  [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
  {M : Type v} [MetricSpace M]

/-- Correspondence-level stability of barcode decorations: for `0 < lam`, an $(r, s)$-correspondence
$R$ between $(L, \varepsilon)$-connected fields induces a
$(2Lr + 2s + 2\varepsilon, \max(2r, (2Lr + 2s + 2\varepsilon) / \lambda))$-correspondence
`reebCorrespondence f g R` between their barcode decorations. -/
theorem isFieldCorrespondence_barcodeDecoration {f : C(X, M)} {g : C(Y, M)} {L ε r s : ℝ}
    {R : Set (X × Y)} (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    (hR : IsFieldCorrespondence r s f g R) {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    IsFieldCorrespondence (2 * L * r + 2 * s + 2 * ε)
      (max (2 * r) ((2 * L * r + 2 * s + 2 * ε) / (lam : ℝ)))
      (barcodeDecoration C coeff k f lam c) (barcodeDecoration C coeff k g lam c)
      (reebCorrespondence f g R) := by
  have := hf.1; have := hf.2.1; have hr := hR.1; have := hR.2.1
  let Δ : ℝ := 2 * L * r + 2 * s + 2 * ε
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  refine ⟨hΔ, le_max_of_le_left (by positivity),
    isMetricCorrespondence_reebCorrespondence f g hR.2.2.1,
    fun q₁ hq₁ q₂ hq₂ ↦ abs_dist_reebCorrespondence_sub_le hf hg hR hq₁ hq₂, ?_⟩
  rintro ⟨_, _⟩ ⟨p, hp, rfl, rfl⟩
  simp only [barcodeDecoration_reebQuotientMap]
  exact edist_oneParamVRSublevelPH_le_of_correspondence C coeff k
    (r := ⟨r, hr⟩) (s := ⟨Δ, hΔ⟩) hR.2.2.1 hR.2.2.2.1
    (fun q hq ↦ abs_reebRadius_sub_le_of_isFieldCorrespondence hf hg hR hp hq) hlam c

private theorem barcode_param_le_bound {L ε r lam : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hr : 0 ≤ r) (hlam : 0 < lam) :
    2 * L * r + 2 * r + 2 * ε ≤ 2 * max 1 (1 / lam) * ((L + 1) * r + ε) ∧
      max (2 * r) ((2 * L * r + 2 * r + 2 * ε) / lam) ≤
        2 * max 1 (1 / lam) * ((L + 1) * r + ε) := by
  have hbase_nn : 0 ≤ (L + 1) * r + ε := by positivity
  have hΔ_eq : 2 * L * r + 2 * r + 2 * ε = 2 * 1 * ((L + 1) * r + ε) := by ring
  have h1 : 2 * L * r + 2 * r + 2 * ε ≤ 2 * max 1 (1 / lam) * ((L + 1) * r + ε) := by
    rw [hΔ_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left 1 (1 / lam)) zero_le_two) hbase_nn
  refine ⟨h1, max_le ?_ ?_⟩
  · have : 0 ≤ 2 * L * r := by positivity
    exact (by linarith : 2 * r ≤ 2 * L * r + 2 * r + 2 * ε).trans h1
  · have hdiv_eq : (2 * L * r + 2 * r + 2 * ε) / lam = 2 * (1 / lam) * ((L + 1) * r + ε) := by
      field_simp
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right 1 (1 / lam)) zero_le_two) hbase_nn

/-- Finiteness of `fieldEGHDist` between barcode decorations of $(L, \varepsilon)$-connected fields
when `0 < lam`. -/
theorem fieldEGHDist_barcodeDecoration_ne_top {f : C(X, M)} {g : C(Y, M)} {L ε : ℝ}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    fieldEGHDist (barcodeDecoration C coeff k f lam c)
      (barcodeDecoration C coeff k g lam c) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos
    (fieldEGHDist_ne_top f.continuous g.continuous) zero_lt_one
  exact fieldEGHDist_ne_top_of_isFieldCorrespondence
    (isFieldCorrespondence_barcodeDecoration C coeff k hf hg hR hlam c)

/-- Gromov–Hausdorff stability of barcode-decorated Reeb spaces: for `0 < lam`,
$d_{\mathrm{GH}}((R_f, B_{f,k}^{\lambda,c}), (R_g, B_{g,k}^{\lambda,c})) \le
2 \max(1, 1/\lambda) ((L + 1) d_{\mathrm{GH}}((X, f), (Y, g)) + \varepsilon)$. -/
theorem fieldGHDist_barcodeDecoration_le {f : C(X, M)} {g : C(Y, M)} {L ε : ℝ}
    (hf : HasLEConnectivity f L ε) (hg : HasLEConnectivity g L ε)
    {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    fieldGHDist (barcodeDecoration C coeff k f lam c) (barcodeDecoration C coeff k g lam c) ≤
      2 * max 1 (1 / (lam : ℝ)) * ((L + 1) * fieldGHDist f g + ε) := by
  have hL := hf.1; have hε := hf.2.1
  have hlamR : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hfin := fieldEGHDist_ne_top f.continuous g.continuous
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let K : ℝ := 2 * max 1 (1 / (lam : ℝ)) * (L + 1)
  have hmax_pos : 0 < max 1 (1 / (lam : ℝ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := η / K
  obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos hfin (div_pos hη hK_pos)
  obtain ⟨hb₁, hb₂⟩ := barcode_param_le_bound hL hε hR.1 hlamR
  have hle := fieldGHDist_le_of_isFieldCorrespondence
    ((isFieldCorrespondence_barcodeDecoration C coeff k hf hg hR hlam c).mono hb₁ hb₂)
  have hcalc :
      2 * max 1 (1 / (lam : ℝ)) * ((L + 1) * (fieldGHDist f g + δ) + ε) =
        2 * max 1 (1 / (lam : ℝ)) * ((L + 1) * fieldGHDist f g + ε) + η := by
    have hK_ne : K ≠ 0 := hK_pos.ne'
    have hexpand :
        2 * max 1 (1 / (lam : ℝ)) * ((L + 1) * (fieldGHDist f g + δ) + ε) =
          2 * max 1 (1 / (lam : ℝ)) * ((L + 1) * fieldGHDist f g + ε) + K * δ := by
      dsimp [K]; ring
    rw [hexpand]; dsimp [δ]; rw [mul_div_cancel₀ η hK_ne]
  linarith

end BarcodeStabilityTheorems

end GeneralCodomain

/-! ### Point-Codomain Collapse and Classical Vietoris–Rips Stability -/

section PointCodomain

/-- When the codomain $M$ is a subsingleton, $\rho_f(x, y) = 0$ identically. -/
@[simp, grind =] theorem reebRadius_eq_zero_of_subsingleton {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    [Subsingleton M] (f : C(X, M)) (x y : X) : reebRadius f x y = 0 := by
  have : PathConnectedSpace X := .of_locallyPathConnectedSpace
  obtain ⟨γ⟩ := PathConnectedSpace.joined x y
  refine le_antisymm ?_ (reebRadius_nonneg f x y)
  refine (reebRadius_le_pathReebCost f γ).trans ((pathReebCost_le_iff f γ).mpr fun t ↦ ?_)
  rw [Subsingleton.elim (f x) (f (γ t)), dist_self]

/-- Over a subsingleton codomain $M$, every $f : C(X, M)$ has $(0, 0)$-connectivity. -/
theorem hasLEConnectivity_zero_of_subsingleton {X : Type u} [PseudoMetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    [Subsingleton M] (f : C(X, M)) : HasLEConnectivity f 0 0 :=
  ⟨le_rfl, le_rfl, fun x y ↦ by simp [reebRadius_eq_zero_of_subsingleton]⟩

/-- When $X$ is preconnected and $M$ is a subsingleton, `ReebSpace f` is a subsingleton. -/
instance instSubsingletonReebSpace_of_subsingleton {X : Type u} [TopologicalSpace X]
    [PreconnectedSpace X] {M : Type v} [TopologicalSpace M] [Subsingleton M] (f : C(X, M)) :
    Subsingleton (ReebSpace f) := by
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  induction q₁ using ReebSpace.ind with
  | h x =>
    induction q₂ using ReebSpace.ind with
    | h y =>
      rw [reebQuotientMap_eq_iff, reebRel_def]
      have hpre : f ⁻¹' {f x} = univ := eq_univ_of_forall fun z ↦ Subsingleton.elim (f z) (f x)
      rw [hpre, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ y

/-- When $X$ is connected and $M$ is a subsingleton, `ReebSpace f` has a unique inhabitant. -/
noncomputable instance instUniqueReebSpace_of_subsingleton {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] {M : Type v} [TopologicalSpace M] [Subsingleton M] (f : C(X, M)) :
    Unique (ReebSpace f) where
  default := Classical.arbitrary (ReebSpace f)
  uniq q := Subsingleton.elim q _

/-- Full-space 1-parameter Vietoris–Rips filtration
$r \mapsto \mathrm{VR}^r(X) = \mathrm{functionRips}(0, r, 0)$ on a pseudometric space $X$. -/
def fullVRFiltration (X : Type u) [PseudoMetricSpace X] :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ≥0 (PreAbstractSimplicialComplex X) where
  obj r := PaperLib.PreAbstractSimplicialComplex.functionRips (fun _ : X ↦ (0 : ℝ)) (r : ℝ) 0
  map h := by
    exact homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono _
      (NNReal.coe_le_coe.mpr h.le) le_rfl)

theorem fullVRFiltration_def (X : Type u) [PseudoMetricSpace X] :
    fullVRFiltration X =
      { obj := fun r ↦ PaperLib.PreAbstractSimplicialComplex.functionRips
          (fun _ : X ↦ (0 : ℝ)) (r : ℝ) 0
        map := fun h ↦ homOfLE (PaperLib.PreAbstractSimplicialComplex.functionRips_mono _
          (NNReal.coe_le_coe.mpr h.le) le_rfl) } := rfl

@[simp, grind =] theorem fullVRFiltration_obj (X : Type u) [PseudoMetricSpace X] (r : ℝ≥0) :
    (fullVRFiltration X).obj r =
      PaperLib.PreAbstractSimplicialComplex.functionRips (fun _ : X ↦ (0 : ℝ)) (r : ℝ) 0 := rfl

theorem mem_fullVRFiltration_obj_iff {X : Type u} [PseudoMetricSpace X] {r : ℝ≥0} {σ : Finset X} :
    σ ∈ (fullVRFiltration X).obj r ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ (r : ℝ) := by
  rw [fullVRFiltration_obj, PaperLib.PreAbstractSimplicialComplex.mem_functionRips_iff]
  exact ⟨fun ⟨hne, hd, _⟩ ↦ ⟨hne, hd⟩, fun ⟨hne, hd⟩ ↦ ⟨hne, hd, fun _ _ ↦ le_rfl⟩⟩

/-- Over a subsingleton codomain $M$, `oneParamVRSublevelFiltration (reebRadius f x) lam c` equals
`fullVRFiltration X` for every $\lambda, c \ge 0$ and $x \in X$. -/
theorem oneParamVRSublevelFiltration_reebRadius_eq_fullVRFiltration_of_subsingleton
    {X : Type u} [PseudoMetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [PseudoMetricSpace M] [Subsingleton M]
    (f : C(X, M)) (x : X) (lam c : ℝ≥0) :
    oneParamVRSublevelFiltration (reebRadius f x) lam c = fullVRFiltration X := by
  refine CategoryTheory.Functor.ext (fun r ↦ SetLike.ext fun σ ↦ ?_)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [mem_oneParamVRSublevelFiltration_obj_iff, mem_fullVRFiltration_obj_iff]
  refine ⟨fun ⟨hne, hd, _⟩ ↦ ⟨hne, hd⟩, fun ⟨hne, hd⟩ ↦ ⟨hne, hd, fun y _ ↦ ?_⟩⟩
  rw [reebRadius_eq_zero_of_subsingleton f x y]; positivity

section BarcodeSubsingleton

variable (C : Type v₁) [Category.{w₁} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (coeff : C) (k : ℕ)

/-- Over a subsingleton codomain $M$, `barcodeDecoration C coeff k f lam c q` equals the persistent
homology of `fullVRFiltration X` for all $\lambda, c \ge 0$ and $q \in R_f$. -/
theorem barcodeDecoration_eq_fullVRPH_of_subsingleton
    {X : Type u} [PseudoMetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [PseudoMetricSpace M] [Subsingleton M]
    (f : C(X, M)) (lam c : ℝ≥0) (q : ReebSpace f) :
    barcodeDecoration C coeff k f lam c q = fullVRFiltration X ⋙ simplicialPHFunctor C coeff k := by
  induction q using ReebSpace.ind with
  | h x =>
    rw [barcodeDecoration_reebQuotientMap,
      oneParamVRSublevelFiltration_reebRadius_eq_fullVRFiltration_of_subsingleton f x lam c]

/-- Over a subsingleton codomain $M$, `barcodeDecoration` is independent of $\lambda, c \ge 0$. -/
theorem barcodeDecoration_eq_of_subsingleton
    {X : Type u} [PseudoMetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [PseudoMetricSpace M] [Subsingleton M]
    (f : C(X, M)) (lam₁ c₁ lam₂ c₂ : ℝ≥0) :
    barcodeDecoration C coeff k f lam₁ c₁ = barcodeDecoration C coeff k f lam₂ c₂ := by
  funext q
  rw [barcodeDecoration_eq_fullVRPH_of_subsingleton, barcodeDecoration_eq_fullVRPH_of_subsingleton]

/-- Over a subsingleton codomain $M$ at $\lambda = 1$, barcode decoration stability specializes to
$d_{\mathrm{GH}}((R_f, B_{f,k}^{1,c}), (R_g, B_{g,k}^{1,c})) \le 2 \, d_{\mathrm{GH}}(X, Y)$. -/
theorem fieldGHDist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton {X Y : Type u}
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {M : Type v} [MetricSpace M] [Subsingleton M] (f : C(X, M)) (g : C(Y, M)) (c : ℝ≥0) :
    fieldGHDist (barcodeDecoration C coeff k f 1 c) (barcodeDecoration C coeff k g 1 c) ≤
      2 * GromovHausdorff.ghDist X Y := by
  have hstab := fieldGHDist_barcodeDecoration_le C coeff k
    (hasLEConnectivity_zero_of_subsingleton f) (hasLEConnectivity_zero_of_subsingleton g)
    zero_lt_one c
  rw [fieldGHDist_eq_ghDist_of_subsingleton f g] at hstab
  have hsimp :
      2 * max 1 (1 / ((1 : ℝ≥0) : ℝ)) * (((0 : ℝ) + 1) * GromovHausdorff.ghDist X Y + 0) =
        2 * GromovHausdorff.ghDist X Y := by norm_num
  linarith

/-- Classical Vietoris–Rips persistent homology stability recovered as the point-evaluation form of
barcode decoration stability over a singleton codomain $M$ at $\lambda = 1$. -/
theorem edist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton {X Y : Type u}
    [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [MetricSpace Y] [CompactSpace Y] [ConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {M : Type v} [MetricSpace M] [Subsingleton M] (f : C(X, M)) (g : C(Y, M)) (c : ℝ≥0)
    (q₁ : ReebSpace f) (q₂ : ReebSpace g) :
    edist (barcodeDecoration C coeff k f 1 c q₁) (barcodeDecoration C coeff k g 1 c q₂) ≤
      ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y) := by
  let B₁ := barcodeDecoration C coeff k f 1 c
  let B₂ := barcodeDecoration C coeff k g 1 c
  have hfin : fieldEGHDist B₁ B₂ ≠ ⊤ :=
    fieldEGHDist_barcodeDecoration_ne_top C coeff k
      (hasLEConnectivity_zero_of_subsingleton f) (hasLEConnectivity_zero_of_subsingleton g)
      zero_lt_one c
  have hgh_le := fieldGHDist_barcodeDecoration_le_two_mul_ghDist_of_subsingleton C coeff k f g c
  have hgh_nn : 0 ≤ 2 * GromovHausdorff.ghDist X Y := (fieldGHDist_nonneg B₁ B₂).trans hgh_le
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hδ_top : δ = ⊤
  · simp [hδ_top]
  obtain ⟨S, hS⟩ := exists_isFieldCorrespondence_of_pos hfin (ENNReal.toReal_pos hδ.ne' hδ_top)
  obtain ⟨q₂', hq₂'⟩ := (GromovHausdorff.isMetricCorrespondence_iff.mp hS.2.2.1).1 q₁
  rw [Subsingleton.elim q₂' q₂] at hq₂'
  calc
    edist (B₁ q₁) (B₂ q₂) ≤ ENNReal.ofReal (fieldGHDist B₁ B₂ + δ.toReal) := hS.2.2.2.2 _ hq₂'
    _ ≤ ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y + δ.toReal) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y) + δ := by
      rw [ENNReal.ofReal_add hgh_nn ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hδ_top]

private theorem fullVRFiltration_eq_oneParam (Z : Type u) [PseudoMetricSpace Z] :
    fullVRFiltration Z = oneParamVRSublevelFiltration (fun _ : Z ↦ (0 : ℝ)) 1 0 := by
  refine CategoryTheory.Functor.ext (fun r ↦ SetLike.ext fun σ ↦ ?_)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  rw [mem_fullVRFiltration_obj_iff, mem_oneParamVRSublevelFiltration_obj_iff]
  exact ⟨fun ⟨hne, hd⟩ ↦ ⟨hne, hd, fun _ _ ↦ by positivity⟩, fun ⟨hne, hd, _⟩ ↦ ⟨hne, hd⟩⟩

/-- Intrinsic classical Vietoris–Rips persistent homology stability for nonempty compact metric
spaces $X$ and $Y$:
$\mathrm{edist}(PH_k(\mathrm{VR}(X)), PH_k(\mathrm{VR}(Y))) \le 2 \, d_{\mathrm{GH}}(X, Y)$. -/
theorem edist_fullVRPH_le_two_mul_ghDist
    {X Y : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    edist (fullVRFiltration X ⋙ simplicialPHFunctor C coeff k)
      (fullVRFiltration Y ⋙ simplicialPHFunctor C coeff k) ≤
      ENNReal.ofReal (2 * GromovHausdorff.ghDist X Y) := by
  have hgh_nn : 0 ≤ GromovHausdorff.ghDist X Y :=
    GromovHausdorff.hausdorffDist_optimal (X := X) (Y := Y) ▸ Metric.hausdorffDist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_cases hδ_top : δ = ⊤
  · simp [hδ_top]
  obtain ⟨R, hR, hdis_lt⟩ := exists_correspondenceDistortion_lt (X := X) (Y := Y)
    (half_pos (ENNReal.toReal_pos hδ.ne' hδ_top))
  have hfinR := GromovHausdorff.correspondenceEDistortion_ne_top R
  let r₀ : ℝ≥0 := ⟨GromovHausdorff.ghDist X Y + δ.toReal / 2, by positivity⟩
  rw [fullVRFiltration_eq_oneParam X, fullVRFiltration_eq_oneParam Y]
  have hle := edist_oneParamVRSublevelPH_le_of_correspondence C coeff k
    (f := fun _ : X ↦ (0 : ℝ)) (g := fun _ : Y ↦ (0 : ℝ)) (r := r₀) (s := 0) hR
    (fun p hp q hq ↦
      (GromovHausdorff.abs_dist_sub_le_correspondenceDistortion hfinR hp hq).trans hdis_lt.le)
    (fun _ _ ↦ by simp) zero_lt_one 0
  have hmax : max (2 * (r₀ : ℝ)) (((0 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ)) =
      2 * GromovHausdorff.ghDist X Y + δ.toReal := by
    have hr₀_nn : 0 ≤ 2 * (r₀ : ℝ) := by positivity
    have hzero : (((0 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ)) = 0 := by norm_num
    rw [hzero, max_eq_left hr₀_nn]
    change 2 * (GromovHausdorff.ghDist X Y + δ.toReal / 2) = _; ring
  rw [hmax] at hle
  exact hle.trans_eq (by
    rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hδ_top])

end BarcodeSubsingleton

end PointCodomain

end BarcodeDecorationStability

/-! ### Discrete Graph Filtration and Barcode Decorations -/

section GraphDecorations

/-- Surjective induction principle for `GraphReebSpace G hG g`. -/
theorem graphReebSpace_ind {V : Type u} {G : SimpleGraph V} {hG : G.Connected}
    {M : Type v} [MetricSpace M] {g : V → M} {P : GraphReebSpace G hG g → Prop}
    (h : ∀ v : V, P (graphReebQuotientMap G hG g v)) (q : GraphReebSpace G hG g) : P q := by
  obtain ⟨v, rfl⟩ := surjective_graphReebQuotientMap G hG g q
  exact h v

/-- The discrete filtration decoration $D_g : R_g \to \mathcal{MF}_{\mathbb{R}}$ assigning to
each class $[v] \in R_g$ the bundled $\mathbb{R}$-metric field $(V, \rho_g(v, \cdot))$. -/
noncomputable def graphFiltrationDecoration {V : Type u} [MetricSpace V] {G : SimpleGraph V}
    (hG : G.Connected) {M : Type v} [MetricSpace M] (g : V → M) :
    GraphReebSpace G hG g → MetricField.{u, 0} ℝ :=
  fun q ↦ MetricField.ofMap (graphReebRadius G g (surjective_graphReebQuotientMap G hG g q).choose)

@[simp, grind =] theorem graphFiltrationDecoration_quotientMap {V : Type u} [MetricSpace V]
    {G : SimpleGraph V} (hG : G.Connected) {M : Type v} [MetricSpace M] (g : V → M) (v : V) :
    graphFiltrationDecoration hG g (graphReebQuotientMap G hG g v) =
      MetricField.ofMap (graphReebRadius G g v) := by
  dsimp [graphFiltrationDecoration]
  congr 1; ext w
  exact graphReebRadius_congr hG g
    (surjective_graphReebQuotientMap G hG g (graphReebQuotientMap G hG g v)).choose_spec rfl

@[simp, grind =] theorem graphFiltrationDecoration_carrier {V : Type u} [MetricSpace V]
    {G : SimpleGraph V} (hG : G.Connected) {M : Type v} [MetricSpace M] (g : V → M)
    (q : GraphReebSpace G hG g) : (graphFiltrationDecoration hG g q).carrier = V := rfl

/-- The discrete barcode decoration
$B_{g, k}^{\lambda, c} : R_g \to \mathrm{PersistenceModule1D}\ C$
assigning to $[v] \in R_g$ the degree-$k$ persistent singular homology of
`oneParamVRSublevelFiltration (graphReebRadius G g v) lam c`. -/
noncomputable def graphBarcodeDecoration (C : Type v₁) [Category.{w₁} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {V : Type u} [PseudoMetricSpace V] {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] (g : V → M) (lam c : ℝ≥0) :
    GraphReebSpace G hG g → PersistenceModule1D C :=
  fun q ↦
    oneParamVRSublevelFiltration
      (graphReebRadius G g (surjective_graphReebQuotientMap G hG g q).choose) lam c ⋙
        simplicialPHFunctor C coeff k

@[simp, grind =] theorem graphBarcodeDecoration_quotientMap (C : Type v₁) [Category.{w₁} C]
    [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {V : Type u} [PseudoMetricSpace V] {G : SimpleGraph V} (hG : G.Connected)
    {M : Type v} [MetricSpace M] (g : V → M) (lam c : ℝ≥0) (v : V) :
    graphBarcodeDecoration C coeff k hG g lam c (graphReebQuotientMap G hG g v) =
      oneParamVRSublevelFiltration (graphReebRadius G g v) lam c ⋙
        simplicialPHFunctor C coeff k := by
  dsimp [graphBarcodeDecoration]
  have hrad :
      graphReebRadius G g
          (surjective_graphReebQuotientMap G hG g (graphReebQuotientMap G hG g v)).choose =
        graphReebRadius G g v :=
    funext fun w ↦ graphReebRadius_congr hG g
      (surjective_graphReebQuotientMap G hG g (graphReebQuotientMap G hG g v)).choose_spec rfl
  rw [hrad]

end GraphDecorations

/-! ### Concrete Geodesic, Metric-Field, and Stability Benchmarks -/

section Benchmarks

private theorem isGeodesicSpace_unitInterval : TauCeti.IsGeodesicSpace unitInterval where
  exists_isGeodesicSegment x y := by
    let clamp : ℝ → unitInterval := fun u ↦
      ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    let γ : ℝ → unitInterval := fun t ↦ clamp (AffineMap.lineMap (x : ℝ) (y : ℝ) t)
    have hγ_coe : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
        (γ t : ℝ) = AffineMap.lineMap (x : ℝ) (y : ℝ) t := fun ht ↦ by
      have hmem := (convex_Icc (0 : ℝ) 1).lineMap_mem x.2 y.2 ht
      dsimp [γ, clamp]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
    refine ⟨γ, ?_⟩
    exact
      { source := Subtype.ext (by
          rw [hγ_coe (left_mem_Icc.mpr zero_le_one), AffineMap.lineMap_apply_zero])
        target := Subtype.ext (by
          rw [hγ_coe (right_mem_Icc.mpr zero_le_one), AffineMap.lineMap_apply_one])
        dist_eq := fun s hs t ht ↦ by
          change dist (γ s : ℝ) (γ t : ℝ) = |s - t| * dist (x : ℝ) (y : ℝ)
          rw [hγ_coe hs, hγ_coe ht, dist_lineMap_lineMap, Real.dist_eq] }

/-- Exact computation of `fieldGHDist` on $X = Y = [0, 1]$ between $f(t) = t$ and
$g(t) = t + \delta$ ($\delta \ge 0$), together with joint non-vacuity of `HasLEConnectivity`,
`hasLEConnectivity_of_isGeodesicSpace`, `hatGHDist_filtrationDecoration_le`, and
`fieldGHDist_barcodeDecoration_le` over `ModuleCat (ZMod 2)`. -/
theorem unitInterval_shiftedLinearField_benchmark {δ : ℝ} (hδ : 0 ≤ δ) :
    let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    let g : C(unitInterval, ℝ) :=
      ⟨fun t ↦ (t : ℝ) + δ, continuous_subtype_val.add continuous_const⟩
    HasLEConnectivity f 1 0 ∧
      HasLEConnectivity g 1 0 ∧
      fieldGHDist f g = δ ∧
      hatGHDist (filtrationDecoration f) (filtrationDecoration g) ≤ 4 * δ ∧
      fieldGHDist
        (barcodeDecoration (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 f 1 0)
        (barcodeDecoration (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 g 1 0) ≤
        4 * δ := by
  let _ : TauCeti.IsGeodesicSpace unitInterval := isGeodesicSpace_unitInterval
  let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(unitInterval, ℝ) :=
    ⟨fun t ↦ (t : ℝ) + δ, continuous_subtype_val.add continuous_const⟩
  have hf_le : HasLEConnectivity f 1 0 :=
    hasLEConnectivity_of_isGeodesicSpace zero_le_one le_rfl f
      (fun x y ↦ by rw [one_mul]; rfl) (fun _ ↦ by simp)
  have hg_le : HasLEConnectivity g 1 0 :=
    hasLEConnectivity_of_isGeodesicSpace zero_le_one le_rfl g
      (fun x y ↦ by
        change |(x : ℝ) + δ - ((y : ℝ) + δ)| ≤ 1 * dist x y
        have hsub : (x : ℝ) + δ - ((y : ℝ) + δ) = (x : ℝ) - (y : ℝ) := by ring
        rw [hsub, one_mul]; rfl)
      (fun _ ↦ by simp)
  have hdfg : fieldGHDist f g = δ := by
    refine le_antisymm ?_ ?_
    · have hdiag :
          IsFieldCorrespondence δ δ f g {p : unitInterval × unitInterval | p.1 = p.2} := by
        rw [isFieldCorrespondence_iff_dist]
        refine ⟨hδ, hδ, isMetricCorrespondence_diagonal unitInterval, ?_, ?_⟩
        · intro p hp q hq; change p.1 = p.2 at hp; change q.1 = q.2 at hq; rw [hp, hq]
          simpa using mul_nonneg zero_le_two hδ
        · intro p hp; change p.1 = p.2 at hp; rw [hp]
          change |(p.2 : ℝ) - ((p.2 : ℝ) + δ)| ≤ δ
          have hsub : (p.2 : ℝ) - ((p.2 : ℝ) + δ) = -δ := by ring
          rw [hsub, abs_neg, abs_of_nonneg hδ]
      exact fieldGHDist_le_of_isFieldCorrespondence hdiag
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      obtain ⟨R, hR⟩ := exists_isFieldCorrespondence_of_pos
        (fieldEGHDist_ne_top f.continuous g.continuous) hη
      obtain ⟨x, hx1⟩ :=
        (GromovHausdorff.isMetricCorrespondence_iff.mp hR.2.2.1).2 (1 : unitInterval)
      have hval := hR.dist_map_le hx1
      change |(x : ℝ) - (1 + δ)| ≤ fieldGHDist f g + η at hval
      linarith [x.2.2, neg_le_abs ((x : ℝ) - (1 + δ))]
  have hhat : hatGHDist (filtrationDecoration f) (filtrationDecoration g) ≤ 4 * δ := by
    have h := hatGHDist_filtrationDecoration_le hf_le hg_le; rw [hdfg] at h; linarith
  have hbar :
      fieldGHDist
        (barcodeDecoration (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 f 1 0)
        (barcodeDecoration (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 g 1 0) ≤
        4 * δ := by
    have h := fieldGHDist_barcodeDecoration_le
      (ModuleCat.{0} (ZMod 2)) (ModuleCat.of (ZMod 2) (ZMod 2)) 0 hf_le hg_le zero_lt_one 0
    rw [hdfg] at h
    have hsimp : 2 * max 1 (1 / ((1 : ℝ≥0) : ℝ)) * (((1 : ℝ) + 1) * δ + 0) = 4 * δ := by
      norm_num; ring
    linarith
  exact ⟨hf_le, hg_le, hdfg, hhat, hbar⟩

end Benchmarks

end Papers.arxiv_2312_01982
