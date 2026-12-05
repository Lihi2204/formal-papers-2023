module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Ordered normed spaces of
   functions of bounded variation", arXiv:2302.11811, https://arxiv.org/abs/2302.11811. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11811.PointwiseOrder
public import Papers.arxiv_2302_11811.VariationFunction

/-!
# Variation Cone, Variation Modulus, and Infimum Supremum-Gauge Norm on $\mathcal{BV}[x, y]$

This module formalizes the nonnegative monotone cone $\mathcal{BV}_0^+$, the induced variation
partial order $\le_0$ and ordered vector space `BVVarOrder`, the variation modulus
$|f|_{\mathcal{V}} := |f(x)| + \mathcal{V}_f$, its positivity, idempotence on $\mathcal{BV}_0^+$,
two-sided domination $|f|_{\mathcal{V}} \pm f \in \mathcal{BV}_0^+$, least-dominator property,
scalar homogeneity, hereditary orthogonality, triangle inequality, binary operations
$f \dot{\vee} g$ and $f \dot{\wedge} g$, and the infimum supremum-gauge norm making
$\mathcal{BV}[x, y]$ an ordered normed space under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_11811.BV.monotoneCone`,
  `Papers.arxiv_2302_11811.BV.isProperCone_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varLe`, `Papers.arxiv_2302_11811.BVVarOrder`:
  nonnegative monotone cone $\mathcal{BV}_0^+$, properness, variation order $\le_0$, and canonical
  ordered real vector space carrier `BVVarOrder x y hxy Y`.
- `Papers.arxiv_2302_11811.BV.varModulus`,
  `Papers.arxiv_2302_11811.BV.varModulus_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varModulus_eq_self_of_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varModulus_add_self_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varModulus_sub_self_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varModulus_le_of_mem_monotoneCone_add_sub`,
  `Papers.arxiv_2302_11811.BV.varModulus_smul`: variation modulus $|f|_{\mathcal{V}}$,
  idempotence on $\mathcal{BV}_0^+$, two-sided domination via $\mathcal{V}_f^\pm$, unconditional
  least-dominator property, and scalar homogeneity.
- `Papers.arxiv_2302_11811.BV.varModulus_sub_eq_add_of_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.not_varModulus_orth_of_sub_mem_monotoneCone`,
  `Papers.arxiv_2302_11811.BV.varModulus_add_le`,
  `Papers.arxiv_2302_11811.BV.varModulus_sub_le`,
  `Papers.arxiv_2302_11811.BV.varDotSup`, `Papers.arxiv_2302_11811.BV.varDotInf`:
  order-hereditary orthogonality under $g - h \in \mathcal{BV}_0^+$, unit-interval counterexample
  to the reversed condition $h - g \in \mathcal{BV}_0^+$, subadditivity, and variation binary
  operations $f \dot{\vee} g$ and $f \dot{\wedge} g$.
- `Papers.arxiv_2302_11811.BV.varSupGaugeSet`,
  `Papers.arxiv_2302_11811.BV.varSupGaugeNorm`,
  `Papers.arxiv_2302_11811.BV.varSupGaugeNorm_eq_supNorm_varModulus`,
  `Papers.arxiv_2302_11811.BV.varSupGaugeNorm_eq_norm_abs_leftPt_add_totalVar`,
  `Papers.arxiv_2302_11811.BVVarSupGauge`,
  `Papers.arxiv_2302_11811.BVVarSupGauge.instIsOrderedNormedSpace`:
  infimum supremum-gauge norm $\inf \{\|g\|_\infty \mid g \in \mathcal{BV}_0^+,\,
  g \pm f \in \mathcal{BV}_0^+\}$, exact identification with $\||f|_{\mathcal{V}}\|_\infty =
  \||f(x)| + \mathcal{V}(f)\|$, and ordered normed space structure under $\le_0$.

## Source correspondence

- `main.tex`, Section 4 (lines 461–529):
  - Theorem 4.6 (`\label{12}`, lines 463–522):
    - Theorem 4.6(1) (lines 466, 484): `BV.monotoneCone`, `BV.isProperCone_monotoneCone`,
      `BV.varLe`, and `BVVarOrder`.
    - Theorem 4.6(2) (lines 470, 490): `BV.varModulus` and
      `BV.varModulus_eq_self_of_mem_monotoneCone`.
    - Theorem 4.6(3) (lines 471, 491–499): `BV.varModulus_add_self_mem_monotoneCone` and
      `BV.varModulus_sub_self_mem_monotoneCone`.
    - Theorem 4.6(4) (lines 472, 500–507): `BV.varModulus_smul`.
    - Theorem 4.6(5) (lines 473, 513): `BV.varModulus_sub_eq_add_of_mem_monotoneCone` and
      `not_varModulus_orth_of_sub_mem_monotoneCone`.
    - Theorem 4.6(6) (lines 474, 514–519): `BV.varModulus_add_le` and `BV.varModulus_sub_le`.
    - Theorem 4.6(7) (lines 476–479, 520): `BV.varDotSup`, `BV.varDotInf`,
      `BV.varDotInf_varLe_left`, `BV.varDotInf_varLe_right`, `BV.left_varLe_varDotSup`, and
      `BV.right_varLe_varDotSup`.
  - Corollary 4.7 (`\label{15}`, lines 526–528): `BV.varSupGaugeSet`, `BV.varSupGaugeNorm`,
    `BV.varSupGaugeNorm_eq_supNorm_varModulus`, `BVVarSupGauge`, and
    `BVVarSupGauge.instIsOrderedNormedSpace`.

## Formalization Notes

- In `main.tex` (`arXiv:2302.11811`), Theorem 4.6(5) (`\label{12}`,
  line 473) prints the hypothesis $h - g \in \mathcal{BV}_0^+$, whereas the proof on line 513
  explicitly assumes $g - h \in \mathcal{BV}_0^+$ ($0 \le_0 h \le_0 g$, matching Definition 2.1(d)
  on lines 107–108). Under the printed condition $h - g \in \mathcal{BV}_0^+$, the conclusion
  $|f - h|_{\mathcal{V}} = f + h$ fails on $[0, 1] \subseteq \mathbb{R}$ with $\mathbb{Y} =
  \mathbb{R}$, for example for $f = h = 1$ and $g = 0$ (or $f = 1$, $g(t) = t$, $h(t) = 1 + t$;
  see `not_varModulus_orth_of_sub_mem_monotoneCone`). Under the proof's intended hypothesis
  $g - h \in \mathcal{BV}_0^+$, $|f - h|_{\mathcal{V}} = f + h$ holds unconditionally
  (`BV.varModulus_sub_eq_add_of_mem_monotoneCone`).
-/

@[expose] public section

open Filter Metric PaperLib Set Topology

namespace Papers.arxiv_2302_11811

/-! ### Nonnegative Monotone Cone $\mathcal{BV}_0^+$ and Variation Order $\le_0$ -/

section MonotoneConeAndVarOrder

variable {X : Type*} [PartialOrder X] {x y : X}

namespace BV

/-- The nonnegative monotonically increasing cone
$\mathcal{BV}_0^+ = \{f \in \mathcal{BV}^+ \mid f \text{ is monotonically increasing}\}$
of `BV x y hxy Y`. -/
def monotoneCone (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    PointedCone ℝ (BV x y hxy Y) where
  carrier := Set.ofPred fun f : BV x y hxy Y ↦ 0 ≤ f ∧ Monotone f
  add_mem' {f g} hf hg := by exact ⟨add_nonneg hf.1 hg.1, hf.2.add hg.2⟩
  zero_mem' := by exact ⟨le_rfl, fun _ _ _ ↦ le_rfl⟩
  smul_mem' c {f} hf := by
    change 0 ≤ (c : ℝ) • f ∧ Monotone ((c : ℝ) • f)
    exact ⟨smul_nonneg c.2 hf.1, fun _ _ hab ↦ smul_le_smul_of_nonneg_left (hf.2 hab) c.2⟩

/-- Definitional unfolding of `BV.monotoneCone` at the carrier-set level. -/
lemma monotoneCone_def (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    (monotoneCone hxy Y : Set (BV x y hxy Y)) =
      Set.ofPred fun f : BV x y hxy Y ↦ 0 ≤ f ∧ Monotone f := rfl

/-- Properness of $\mathcal{BV}_0^+$: `BV.monotoneCone hxy Y` contains no nonzero opposite pair. -/
theorem isProperCone_monotoneCone (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] :
    IsProperCone (monotoneCone hxy Y) :=
  fun _ hf hnf ↦ isProperCone_positiveCone hxy Y hf.1 hnf.1

section ConeAPI

variable {hxy : x ≤ y} {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

@[simp, grind =]
lemma mem_monotoneCone_iff {f : BV x y hxy Y} :
    f ∈ monotoneCone hxy Y ↔ 0 ≤ f ∧ Monotone f := Iff.rfl

/-- Inclusion $\mathcal{BV}_0^+ \subseteq \mathcal{BV}^+$ of pointed cones. -/
theorem monotoneCone_le_positiveCone (hxy : x ≤ y) :
    monotoneCone hxy Y ≤ positiveCone hxy Y :=
  fun _ hf ↦ hf.1

/-- Nonnegative real scalar closure of `BV.monotoneCone`. -/
theorem smul_mem_monotoneCone {α : ℝ} (hα : 0 ≤ α) {f : BV x y hxy Y}
    (hf : f ∈ monotoneCone hxy Y) : α • f ∈ monotoneCone hxy Y :=
  ⟨smul_nonneg hα hf.1, fun _ _ hab ↦ smul_le_smul_of_nonneg_left (hf.2 hab) hα⟩

/-- A constant function `constBV hxy c` belongs to `BV.monotoneCone hxy Y` iff `0 ≤ c`. -/
theorem constBV_mem_monotoneCone_iff {c : Y} :
    constBV hxy c ∈ monotoneCone hxy Y ↔ 0 ≤ c :=
  ⟨fun h ↦ h.1 (leftPt hxy), fun hc ↦ ⟨fun _ ↦ hc, monotone_const⟩⟩

/-- The variation partial order $f \le_0 g$ on `BV x y hxy Y`, defined by
$g - f \in \mathcal{BV}_0^+$. -/
def varLe (f g : BV x y hxy Y) : Prop :=
  g - f ∈ monotoneCone hxy Y

/-- Definitional unfolding of `BV.varLe`. -/
lemma varLe_def (f g : BV x y hxy Y) :
    f.varLe g = (g - f ∈ monotoneCone hxy Y) := rfl

@[simp, grind =]
lemma varLe_iff {f g : BV x y hxy Y} :
    f.varLe g ↔ 0 ≤ g - f ∧ Monotone (g - f) := Iff.rfl

/-- Reflexivity of `BV.varLe`. -/
theorem varLe_refl (f : BV x y hxy Y) : f.varLe f := by
  rw [varLe_def, sub_self]; exact (monotoneCone hxy Y).zero_mem

/-- Transitivity of `BV.varLe`. -/
theorem varLe_trans {f g h : BV x y hxy Y} (hfg : f.varLe g) (hgh : g.varLe h) :
    f.varLe h := by
  rw [varLe_def]
  have hEq : h - f = (h - g) + (g - f) := by abel
  rw [hEq]; exact (monotoneCone hxy Y).add_mem hgh hfg

/-- Antisymmetry of `BV.varLe`. -/
theorem varLe_antisymm {f g : BV x y hxy Y} (hfg : f.varLe g) (hgf : g.varLe f) :
    f = g :=
  (isProperCone_iff_antisymm_sub_mem (monotoneCone hxy Y)).mp
    (isProperCone_monotoneCone hxy Y) f g hfg hgf

/-- The variation order refines the pointwise order: $f \le_0 g \implies f \le g$. -/
theorem le_of_varLe {f g : BV x y hxy Y} (h : f.varLe g) : f ≤ g :=
  sub_nonneg.mp h.1

/-- Characterization of $0 \le_0 f$ via membership in `BV.monotoneCone`. -/
theorem zero_varLe_iff {f : BV x y hxy Y} :
    (0 : BV x y hxy Y).varLe f ↔ f ∈ monotoneCone hxy Y := by
  rw [varLe_def, sub_zero]

/-- Translation invariance of `BV.varLe` under left addition. -/
theorem varLe_add_left {f g : BV x y hxy Y} (hfg : f.varLe g) (c : BV x y hxy Y) :
    (c + f).varLe (c + g) := by
  rw [varLe_def]
  have hEq : (c + g) - (c + f) = g - f := by abel
  rwa [hEq]

/-- Translation invariance of `BV.varLe` under right addition. -/
theorem varLe_add_right {f g : BV x y hxy Y} (hfg : f.varLe g) (c : BV x y hxy Y) :
    (f + c).varLe (g + c) := by
  rw [varLe_def]
  have hEq : (g + c) - (f + c) = g - f := by abel
  rwa [hEq]

/-- Negation reversal of `BV.varLe`. -/
theorem neg_varLe_neg_iff {f g : BV x y hxy Y} :
    (-f).varLe (-g) ↔ g.varLe f := by
  rw [varLe_def, varLe_def]
  have hEq : -g - -f = f - g := by abel
  rw [hEq]

/-- Nonnegative scalar monotonicity of `BV.varLe`. -/
theorem smul_varLe_smul_of_nonneg {α : ℝ} (hα : 0 ≤ α) {f g : BV x y hxy Y} (hfg : f.varLe g) :
    (α • f).varLe (α • g) := by
  rw [varLe_def, ← smul_sub]; exact smul_mem_monotoneCone hα hfg

end ConeAPI

end BV

/-! ### Canonical Ordered Vector Space Carrier `BVVarOrder` -/

/-- Canonical ordered real vector space carrier equipping `BV x y hxy Y` with the variation partial
order $f \le_0 g \iff g - f \in \mathcal{BV}_0^+$. -/
@[ext]
structure BVVarOrder (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] where
  /-- Underlying bounded-variation function in `BV x y hxy Y`. -/
  ofVarOrder : BV x y hxy Y

namespace BVVarOrder

variable {hxy : x ≤ y} {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Wrap `f : BV x y hxy Y` into `BVVarOrder x y hxy Y`. -/
def toVarOrder (f : BV x y hxy Y) : BVVarOrder x y hxy Y := ⟨f⟩

@[simp] lemma ofVarOrder_toVarOrder (f : BV x y hxy Y) : (toVarOrder f).ofVarOrder = f := rfl
@[simp] lemma toVarOrder_ofVarOrder (f : BVVarOrder x y hxy Y) : toVarOrder f.ofVarOrder = f := rfl

/-- Pointwise function coercion on `BVVarOrder x y hxy Y`. -/
instance instFunLike : FunLike (BVVarOrder x y hxy Y) (Set.Icc x y) Y where
  coe f := f.ofVarOrder
  coe_injective _ _ h := BVVarOrder.ext (BV.ext h)

@[simp] lemma coe_toVarOrder (f : BV x y hxy Y) :
    ((toVarOrder f : BVVarOrder x y hxy Y) : Set.Icc x y → Y) = f := rfl
@[simp] lemma toVarOrder_apply (f : BV x y hxy Y) (z : Set.Icc x y) : toVarOrder f z = f z := rfl
@[simp] lemma ofVarOrder_apply (f : BVVarOrder x y hxy Y) (z : Set.Icc x y) :
    f.ofVarOrder z = f z := rfl

/-- Pointwise additive group structure on `BVVarOrder x y hxy Y`. -/
instance instAddCommGroup : AddCommGroup (BVVarOrder x y hxy Y) :=
  let _ : Zero (BVVarOrder x y hxy Y) := ⟨⟨0⟩⟩
  let _ : Add (BVVarOrder x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarOrder + g.ofVarOrder⟩⟩
  let _ : Neg (BVVarOrder x y hxy Y) := ⟨fun f ↦ ⟨-f.ofVarOrder⟩⟩
  let _ : Sub (BVVarOrder x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarOrder - g.ofVarOrder⟩⟩
  let _ : SMul ℕ (BVVarOrder x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarOrder⟩⟩
  let _ : SMul ℤ (BVVarOrder x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarOrder⟩⟩
  Function.Injective.addCommGroup ofVarOrder (fun _ _ ↦ BVVarOrder.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on `BVVarOrder x y hxy Y`. -/
instance instModuleReal : Module ℝ (BVVarOrder x y hxy Y) :=
  let _ : SMul ℝ (BVVarOrder x y hxy Y) := ⟨fun α f ↦ ⟨α • f.ofVarOrder⟩⟩
  Function.Injective.module ℝ ⟨⟨ofVarOrder, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BVVarOrder.ext)
    fun _ _ ↦ rfl

@[simp] lemma ofVarOrder_zero : (0 : BVVarOrder x y hxy Y).ofVarOrder = 0 := rfl
@[simp] lemma ofVarOrder_add (f g : BVVarOrder x y hxy Y) :
    (f + g).ofVarOrder = f.ofVarOrder + g.ofVarOrder := rfl
@[simp] lemma ofVarOrder_neg (f : BVVarOrder x y hxy Y) : (-f).ofVarOrder = -f.ofVarOrder := rfl
@[simp] lemma ofVarOrder_sub (f g : BVVarOrder x y hxy Y) :
    (f - g).ofVarOrder = f.ofVarOrder - g.ofVarOrder := rfl
@[simp] lemma ofVarOrder_smul (α : ℝ) (f : BVVarOrder x y hxy Y) :
    (α • f).ofVarOrder = α • f.ofVarOrder := rfl

@[simp] lemma toVarOrder_zero : toVarOrder (0 : BV x y hxy Y) = 0 := rfl
@[simp] lemma toVarOrder_add (f g : BV x y hxy Y) :
    toVarOrder (f + g) = toVarOrder f + toVarOrder g := rfl
@[simp] lemma toVarOrder_neg (f : BV x y hxy Y) : toVarOrder (-f) = -toVarOrder f := rfl
@[simp] lemma toVarOrder_sub (f g : BV x y hxy Y) :
    toVarOrder (f - g) = toVarOrder f - toVarOrder g := rfl
@[simp] lemma toVarOrder_smul (α : ℝ) (f : BV x y hxy Y) :
    toVarOrder (α • f) = α • toVarOrder f := rfl

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BVVarOrder x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BVVarOrder x y hxy Y) (z : Set.Icc x y) :
    (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BVVarOrder x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BVVarOrder x y hxy Y) (z : Set.Icc x y) :
    (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BVVarOrder x y hxy Y) (z : Set.Icc x y) :
    (α • f) z = α • f z := rfl

/-- Variation partial order $\le_0$ on `BVVarOrder x y hxy Y` induced by `BV.monotoneCone`. -/
instance instPartialOrder : PartialOrder (BVVarOrder x y hxy Y) where
  le f g := f.ofVarOrder.varLe g.ofVarOrder
  le_refl f := BV.varLe_refl f.ofVarOrder
  le_trans _ _ _ h₁₂ h₂₃ := BV.varLe_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := BVVarOrder.ext (BV.varLe_antisymm h₁₂ h₂₁)

@[simp, grind =]
lemma le_iff_varLe {f g : BVVarOrder x y hxy Y} :
    f ≤ g ↔ f.ofVarOrder.varLe g.ofVarOrder := Iff.rfl

lemma toVarOrder_le_toVarOrder {f g : BV x y hxy Y} :
    toVarOrder f ≤ toVarOrder g ↔ f.varLe g := Iff.rfl

lemma nonneg_iff_mem_monotoneCone {f : BVVarOrder x y hxy Y} :
    0 ≤ f ↔ f.ofVarOrder ∈ BV.monotoneCone hxy Y :=
  BV.zero_varLe_iff

/-- Translation-invariant ordered additive group structure on `BVVarOrder x y hxy Y`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BVVarOrder x y hxy Y) where
  add_le_add_left _ _ hfg c := BV.varLe_add_right hfg c.ofVarOrder

/-- Nonnegative real scalar monotonicity on `BVVarOrder x y hxy Y`. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (BVVarOrder x y hxy Y) where
  smul_le_smul_of_nonneg_left _ hα _ _ hfg := BV.smul_varLe_smul_of_nonneg hα hfg

/-- Archimedean property of the positive cone $\mathcal{BV}_0^+$ on `BVVarOrder x y hxy Y` whenever
`Y` has an Archimedean positive cone. -/
instance instIsArchimedeanCone [IsArchimedeanCone Y] :
    IsArchimedeanCone (BVVarOrder x y hxy Y) where
  nonneg_of_forall_pos_smul_add f g hg h := by
    rw [nonneg_iff_mem_monotoneCone] at hg ⊢
    refine ⟨fun z ↦ IsArchimedeanCone.nonneg_of_forall_pos_smul_add (hg.1 z) fun ε hε ↦ ?_,
      fun z₁ z₂ hz ↦ sub_nonneg.mp <|
        IsArchimedeanCone.nonneg_of_forall_pos_smul_add (sub_nonneg.mpr (hg.2 hz)) fun ε hε ↦ ?_⟩
    · exact (nonneg_iff_mem_monotoneCone.mp (h ε hε)).1 z
    · have hm := (nonneg_iff_mem_monotoneCone.mp (h ε hε)).2 hz
      have hsub := sub_nonneg.mpr hm
      simp only [ofVarOrder_add, ofVarOrder_smul, BV.add_apply, BV.smul_apply,
        ofVarOrder_apply] at hsub ⊢
      have hEq : (ε • g z₂ + f z₂) - (ε • g z₁ + f z₁) =
          ε • (g z₂ - g z₁) + (f z₂ - f z₁) := by rw [smul_sub]; abel
      rwa [hEq] at hsub

end BVVarOrder

end MonotoneConeAndVarOrder

/-! ### Variation Modulus $|f|_{\mathcal{V}} := |f(x)| + \mathcal{V}_f$ and Variation Calculus -/

section VariationModulus

namespace BV

section GeneralPartialOrder

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Variation modulus $|f|_{\mathcal{V}} := |f(x)| + \mathcal{V}_f \in \mathcal{BV}_0^+$ of a
function `f : BV x y hxy Y`. -/
noncomputable def varModulus (f : BV x y hxy Y) : BV x y hxy Y :=
  constBV hxy |f (leftPt hxy)| + f.variation

/-- Definitional unfolding of `BV.varModulus`. -/
lemma varModulus_def (f : BV x y hxy Y) :
    f.varModulus = constBV hxy |f (leftPt hxy)| + f.variation := rfl

@[simp]
lemma varModulus_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    f.varModulus z = _root_.abs (f (leftPt hxy)) + variationFun hxy f z := rfl

/-- Pointwise evaluation of `BV.varModulus` written in terms of `|·|` and `BV.variation`. -/
lemma varModulus_apply_aos (f : BV x y hxy Y) (z : Set.Icc x y) :
    f.varModulus z = |f (leftPt hxy)| + f.variation z := rfl

/-- Value of `BV.varModulus` at the left endpoint `leftPt hxy`. -/
theorem varModulus_leftPt (f : BV x y hxy Y) :
    f.varModulus (leftPt hxy) = |f (leftPt hxy)| := by
  simp [Abs.abs_eq_abs]

/-- Value of `BV.varModulus` at the right endpoint `rightPt hxy`. -/
theorem varModulus_rightPt (f : BV x y hxy Y) :
    f.varModulus (rightPt hxy) = |f (leftPt hxy)| + f.totalVar := by
  simp [Abs.abs_eq_abs, totalVar_def]

/-- Nonnegativity $0 \le |f|_{\mathcal{V}}$ of the variation modulus. -/
theorem varModulus_nonneg (f : BV x y hxy Y) : 0 ≤ f.varModulus :=
  add_nonneg (fun _ ↦ abs_nonneg _) f.variation_nonneg

/-- Monotonicity of the variation modulus $|f|_{\mathcal{V}}$ on `[x, y]`. -/
theorem monotone_varModulus (f : BV x y hxy Y) : Monotone f.varModulus :=
  monotone_const.add f.monotone_variation

/-- The variation modulus maps `BV x y hxy Y` into `BV.monotoneCone hxy Y` ($\mathcal{BV}_0^+$). -/
theorem varModulus_mem_monotoneCone (f : BV x y hxy Y) :
    f.varModulus ∈ monotoneCone hxy Y :=
  ⟨f.varModulus_nonneg, f.monotone_varModulus⟩

/-- Total variation of $|f|_{\mathcal{V}}$ coincides with $\mathcal{V}(f)$. -/
@[simp]
theorem totalVar_varModulus (f : BV x y hxy Y) : f.varModulus.totalVar = f.totalVar := by
  rw [totalVar_def, totalVar_eq_sub_of_monotone f.monotone_varModulus,
    f.varModulus_rightPt, f.varModulus_leftPt, add_sub_cancel_left]

/-- Identity property on $\mathcal{BV}_0^+$: if $f \in \mathcal{BV}_0^+$, then
$|f|_{\mathcal{V}} = f$. -/
theorem varModulus_eq_self_of_mem_monotoneCone {f : BV x y hxy Y}
    (hf : f ∈ monotoneCone hxy Y) : f.varModulus = f := by
  have hx : |f (leftPt hxy)| = f (leftPt hxy) := by
    rw [Abs.abs_eq_abs, abs_of_nonneg (hf.1 (leftPt hxy))]
  rw [varModulus_def, hx, f.variation_eq_sub_of_monotone hf.2, add_sub_cancel]

/-- Characterization: $|f|_{\mathcal{V}} = f$ holds if and only if $f \in \mathcal{BV}_0^+$. -/
theorem varModulus_eq_self_iff_mem_monotoneCone {f : BV x y hxy Y} :
    f.varModulus = f ↔ f ∈ monotoneCone hxy Y :=
  ⟨fun h ↦ h ▸ f.varModulus_mem_monotoneCone, varModulus_eq_self_of_mem_monotoneCone⟩

/-- Idempotence of the variation modulus: $||f|_{\mathcal{V}}|_{\mathcal{V}} = |f|_{\mathcal{V}}$.
-/
@[simp]
theorem varModulus_varModulus (f : BV x y hxy Y) :
    f.varModulus.varModulus = f.varModulus :=
  varModulus_eq_self_of_mem_monotoneCone f.varModulus_mem_monotoneCone

/-- Explicit Jordan-type identity $|f|_{\mathcal{V}} + f = (|f(x)| + f(x)) + 2\mathcal{V}_f^+$. -/
theorem varModulus_add_self_eq (f : BV x y hxy Y) :
    f.varModulus + f =
      constBV hxy (|f (leftPt hxy)| + f (leftPt hxy)) + (2 : ℝ) • f.posVariation := by
  ext z
  simp only [toFun_eq_coe, add_apply, varModulus_apply_aos, variation_apply, constBV_apply,
    smul_apply, posVariation_apply, posVariationFun_def, smul_inv_smul₀ (two_ne_zero' ℝ)]
  abel

/-- Explicit Jordan-type identity $|f|_{\mathcal{V}} - f = (|f(x)| - f(x)) + 2\mathcal{V}_f^-$. -/
theorem varModulus_sub_self_eq (f : BV x y hxy Y) :
    f.varModulus - f =
      constBV hxy (|f (leftPt hxy)| - f (leftPt hxy)) + (2 : ℝ) • f.negVariation := by
  ext z
  simp only [toFun_eq_coe, sub_apply, add_apply, varModulus_apply_aos, variation_apply,
    constBV_apply, smul_apply, negVariation_apply, negVariationFun_def,
    smul_inv_smul₀ (two_ne_zero' ℝ)]
  abel

/-- Two-sided cone domination (positive sign): $|f|_{\mathcal{V}} + f \in \mathcal{BV}_0^+$ for
every `f : BV x y hxy Y`. -/
theorem varModulus_add_self_mem_monotoneCone (f : BV x y hxy Y) :
    f.varModulus + f ∈ monotoneCone hxy Y := by
  rw [f.varModulus_add_self_eq]
  have hx : 0 ≤ |f (leftPt hxy)| + f (leftPt hxy) := by
    simpa only [add_comm] using neg_le_iff_add_nonneg.mp (neg_le_abs_aos (f (leftPt hxy)))
  exact (monotoneCone hxy Y).add_mem (constBV_mem_monotoneCone_iff.mpr hx)
    (smul_mem_monotoneCone zero_le_two ⟨f.posVariation_nonneg, f.monotone_posVariation⟩)

/-- Two-sided cone domination (negative sign): $|f|_{\mathcal{V}} - f \in \mathcal{BV}_0^+$ for
every `f : BV x y hxy Y`. -/
theorem varModulus_sub_self_mem_monotoneCone (f : BV x y hxy Y) :
    f.varModulus - f ∈ monotoneCone hxy Y := by
  rw [f.varModulus_sub_self_eq]
  have hx : 0 ≤ |f (leftPt hxy)| - f (leftPt hxy) :=
    sub_nonneg.mpr (self_le_abs_aos (f (leftPt hxy)))
  exact (monotoneCone hxy Y).add_mem (constBV_mem_monotoneCone_iff.mpr hx)
    (smul_mem_monotoneCone zero_le_two ⟨f.negVariation_nonneg, f.monotone_negVariation⟩)

/-- Variation-order upper bound $f \le_0 |f|_{\mathcal{V}}$. -/
theorem self_varLe_varModulus (f : BV x y hxy Y) : f.varLe f.varModulus :=
  f.varModulus_sub_self_mem_monotoneCone

/-- Variation-order lower bound $-f \le_0 |f|_{\mathcal{V}}$. -/
theorem neg_self_varLe_varModulus (f : BV x y hxy Y) : (-f).varLe f.varModulus := by
  simpa only [varLe_def, sub_neg_eq_add] using f.varModulus_add_self_mem_monotoneCone

/-- Pointwise modulus domination $|f| \le |f|_{\mathcal{V}}$ on `[x, y]`. -/
theorem abs_le_varModulus (f : BV x y hxy Y) : |f| ≤ f.varModulus :=
  fun z ↦ sup_le ((le_of_varLe f.self_varLe_varModulus) z)
    ((le_of_varLe f.neg_self_varLe_varModulus) z)

/-- Unconditional least-dominator property: over any `PartialOrder X`, if $g \in \mathcal{BV}_0^+$
satisfies $g + f \in \mathcal{BV}_0^+$ and $g - f \in \mathcal{BV}_0^+$, then
$|f|_{\mathcal{V}} \le g$ pointwise on `[x, y]`. -/
theorem varModulus_le_of_mem_monotoneCone_add_sub {f g : BV x y hxy Y}
    (_hg : g ∈ monotoneCone hxy Y) (hadd : g + f ∈ monotoneCone hxy Y)
    (hsub : g - f ∈ monotoneCone hxy Y) : f.varModulus ≤ g := by
  intro z
  have hx_le₁ : f (leftPt hxy) ≤ g (leftPt hxy) := sub_nonneg.mp (hsub.1 (leftPt hxy))
  have hx_le₂ : -f (leftPt hxy) ≤ g (leftPt hxy) := by
    have h0 : 0 ≤ g (leftPt hxy) + f (leftPt hxy) := hadd.1 (leftPt hxy)
    exact neg_le_iff_add_nonneg.mpr (by simpa only [add_comm] using h0)
  have hx_abs : |f (leftPt hxy)| ≤ g (leftPt hxy) := by
    rw [Abs.abs_eq_abs]; exact abs_le'.mpr ⟨hx_le₁, hx_le₂⟩
  have hvar : f.variation z ≤ g z - g (leftPt hxy) := by
    rw [variation_apply, variationFun_def]
    refine (f.isBV.restrictLeft (hxz := z.2.1) (hzy := z.2.2)).totalVar_le fun P ↦ ?_
    let gz : Set.Icc x z.1 → Y := Papers.arxiv_2302_11811.restrictLeft z.2.1 z.2.2 g
    have htel : P.pairSum z.2.1 (fun a b ↦ gz b - gz a) = g z - g (leftPt hxy) := by
      rw [P.pairSum_sub_telescope z.2.1 gz]
      have hr : gz (rightPt z.2.1) = g z :=
        congrArg g (Subtype.ext (coe_rightPt z.2.1))
      have hl : gz (leftPt z.2.1) = g (leftPt hxy) :=
        congrArg g (Subtype.ext ((coe_leftPt z.2.1).trans (coe_leftPt hxy).symm))
      rw [hr, hl]
    rw [Partition.sum_def, ← htel]
    refine P.pairSum_le_pairSum z.2.1 fun a b hab ↦ ?_
    let a' : Set.Icc x y := ⟨a.1, a.2.1, a.2.2.trans z.2.2⟩
    let b' : Set.Icc x y := ⟨b.1, b.2.1, b.2.2.trans z.2.2⟩
    have hab' : a' ≤ b' := Subtype.mk_le_mk.mpr hab.le
    have h₁ : f b' - f a' ≤ g b' - g a' := by
      have hm := sub_nonneg.mpr (hsub.2 hab')
      have hEq : (g - f) b' - (g - f) a' = (g b' - g a') - (f b' - f a') := by
        simp only [sub_apply]; abel
      exact sub_nonneg.mp (hEq ▸ hm)
    have h₂ : -(f b' - f a') ≤ g b' - g a' := by
      have hm := sub_nonneg.mpr (hadd.2 hab')
      have hEq : (g + f) b' - (g + f) a' = (g b' - g a') - -(f b' - f a') := by
        simp only [add_apply]; abel
      exact sub_nonneg.mp (hEq ▸ hm)
    simp only [restrictLeft_apply, gz, Abs.abs_eq_abs]
    exact abs_le'.mpr ⟨h₁, h₂⟩
  calc f.varModulus z
    _ = |f (leftPt hxy)| + f.variation z := rfl
    _ ≤ g (leftPt hxy) + (g z - g (leftPt hxy)) := add_le_add hx_abs hvar
    _ = g z := by abel

/-- Absolute scalar homogeneity $|\alpha f|_{\mathcal{V}} = |\alpha| |f|_{\mathcal{V}}$ for all
$\alpha \in \mathbb{R}$ and $f \in \mathcal{BV}[x, y]$. -/
theorem varModulus_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).varModulus = _root_.abs α • f.varModulus := by
  ext z
  simp only [toFun_eq_coe, varModulus_apply_aos, smul_apply, Abs.abs_eq_abs,
    VectorLattice.abs_smul, f.variation_smul, smul_add]

@[simp]
theorem varModulus_zero : (0 : BV x y hxy Y).varModulus = 0 := by
  ext z; simp

@[simp]
theorem varModulus_neg (f : BV x y hxy Y) : (-f).varModulus = f.varModulus := by
  calc (-f).varModulus = ((-1 : ℝ) • f).varModulus := by rw [neg_one_smul]
    _ = _root_.abs (-1 : ℝ) • f.varModulus := varModulus_smul (-1) f
    _ = f.varModulus := by simp

@[simp]
theorem varModulus_constBV (c : Y) :
    (constBV hxy c).varModulus = constBV hxy (_root_.abs c) := by
  rw [varModulus_def, constBV_apply, variation_constBV, add_zero, Abs.abs_eq_abs]

/-- Positive-definite vanishing of `BV.varModulus`: $|f|_{\mathcal{V}} = 0 \iff f = 0$. -/
@[simp]
theorem varModulus_eq_zero_iff {f : BV x y hxy Y} :
    f.varModulus = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact varModulus_zero⟩
  have hleft : f (leftPt hxy) = 0 := by
    have h0 := congrArg (fun g : BV x y hxy Y ↦ g (leftPt hxy)) h
    rw [f.varModulus_leftPt, zero_apply] at h0
    exact abs_eq_zero_iff_aos.mp h0
  have htot : f.totalVar = 0 := by
    have h1 := congrArg (fun g : BV x y hxy Y ↦ g (rightPt hxy)) h
    rw [f.varModulus_rightPt, hleft, abs_zero_aos, zero_add, zero_apply] at h1
    exact h1
  exact BV.ext (funext fun z ↦ (f.totalVar_eq_zero_iff_apply.mp htot z).trans hleft)

/-- Order-hereditary stability of variation-modulus orthogonality: for $f, g, h \in
\mathcal{BV}_0^+$ with $|f - g|_{\mathcal{V}} = f + g$ and $g - h \in \mathcal{BV}_0^+$
($h \le_0 g$), one has $|f - h|_{\mathcal{V}} = f + h$. -/
theorem varModulus_sub_eq_add_of_mem_monotoneCone {f g h : BV x y hxy Y}
    (hf : f ∈ monotoneCone hxy Y) (hg : g ∈ monotoneCone hxy Y) (hh : h ∈ monotoneCone hxy Y)
    (horth : (f - g).varModulus = f + g) (hgh : g - h ∈ monotoneCone hxy Y) :
    (f - h).varModulus = f + h := by
  have horth_x : |f (leftPt hxy) - g (leftPt hxy)| = f (leftPt hxy) + g (leftPt hxy) := by
    have hx := congrArg (fun u : BV x y hxy Y ↦ u (leftPt hxy)) horth
    simpa only [varModulus_leftPt, sub_apply, add_apply] using hx
  have hhx_nonneg : 0 ≤ h (leftPt hxy) := hh.1 (leftPt hxy)
  have hhx_le_gx : h (leftPt hxy) ≤ g (leftPt hxy) := sub_nonneg.mp (hgh.1 (leftPt hxy))
  have horth_hx : |f (leftPt hxy) - h (leftPt hxy)| = f (leftPt hxy) + h (leftPt hxy) :=
    (AlgOrth.mono_right (algOrth_iff_abs_sub_eq_add.mpr horth_x) hhx_nonneg hhx_le_gx).2.2
  have hvf : f.variation = f - constBV hxy (f (leftPt hxy)) := f.variation_eq_sub_of_monotone hf.2
  have hvg : g.variation = g - constBV hxy (g (leftPt hxy)) := g.variation_eq_sub_of_monotone hg.2
  have hvh : h.variation = h - constBV hxy (h (leftPt hxy)) := h.variation_eq_sub_of_monotone hh.2
  have hv_gh : (g - h).variation = g.variation - h.variation := by
    rw [(g - h).variation_eq_sub_of_monotone hgh.2, hvg, hvh]
    ext z; simp only [toFun_eq_coe, sub_apply, constBV_apply]; abel
  have hv_fg : (f - g).variation = f.variation + g.variation := by
    ext z
    have hxz := congrArg (fun u : BV x y hxy Y ↦ u z) horth
    simp only [varModulus_apply_aos, sub_apply, horth_x, add_apply] at hxz
    have hvfz := congrArg (fun u : BV x y hxy Y ↦ u z) hvf
    have hvgz := congrArg (fun u : BV x y hxy Y ↦ u z) hvg
    simp only [sub_apply, constBV_apply] at hvfz hvgz
    simp only [toFun_eq_coe, add_apply, hvfz, hvgz]
    exact eq_of_sub_eq_zero (by
      have hlin : (f - g).variation z - ((f z - f (leftPt hxy)) + (g z - g (leftPt hxy))) =
          (f (leftPt hxy) + g (leftPt hxy) + (f - g).variation z) - (f z + g z) := by abel
      rw [hlin, hxz, sub_self])
  have hv_fh : (f - h).variation = f.variation + h.variation := by
    refine le_antisymm (BV.variation_sub_le f h) ?_
    have hdecomp : f - g = (f - h) - (g - h) := by abel
    have htri : (f - g).variation ≤ (f - h).variation + (g - h).variation := by
      rw [hdecomp]; exact BV.variation_sub_le (f - h) (g - h)
    rw [hv_fg, hv_gh] at htri
    intro z
    have hz := sub_nonneg.mpr (htri z)
    simp only [add_apply, sub_apply] at hz ⊢
    have hEq : ((f - h).variation z + (g.variation z - h.variation z)) -
        (f.variation z + g.variation z) =
        (f - h).variation z - (f.variation z + h.variation z) := by abel
    exact sub_nonneg.mp (hEq ▸ hz)
  ext z
  have hvfz := congrArg (fun u : BV x y hxy Y ↦ u z) hvf
  have hvhz := congrArg (fun u : BV x y hxy Y ↦ u z) hvh
  simp only [sub_apply, constBV_apply] at hvfz hvhz
  simp only [toFun_eq_coe, varModulus_apply_aos, sub_apply, horth_hx, hv_fh, add_apply, hvfz, hvhz]
  abel

/-- Pointwise subadditivity $|f + g|_{\mathcal{V}} \le |f|_{\mathcal{V}} + |g|_{\mathcal{V}}$ on
`BV x y hxy Y`. -/
theorem varModulus_add_le (f g : BV x y hxy Y) :
    (f + g).varModulus ≤ f.varModulus + g.varModulus := by
  intro z
  simp only [varModulus_apply_aos, add_apply]
  have hx : |f (leftPt hxy) + g (leftPt hxy)| ≤ |f (leftPt hxy)| + |g (leftPt hxy)| := by
    simpa only [Abs.abs_eq_abs] using abs_add_le (f (leftPt hxy)) (g (leftPt hxy))
  have hv : (f + g).variation z ≤ f.variation z + g.variation z := BV.variation_add_le f g z
  calc |f (leftPt hxy) + g (leftPt hxy)| + (f + g).variation z
    _ ≤ (|f (leftPt hxy)| + |g (leftPt hxy)|) + (f.variation z + g.variation z) :=
        add_le_add hx hv
    _ = (|f (leftPt hxy)| + f.variation z) + (|g (leftPt hxy)| + g.variation z) := by abel

/-- Pointwise subtractive subadditivity $|f - g|_{\mathcal{V}} \le |f|_{\mathcal{V}} +
|g|_{\mathcal{V}}$ on `BV x y hxy Y`. -/
theorem varModulus_sub_le (f g : BV x y hxy Y) :
    (f - g).varModulus ≤ f.varModulus + g.varModulus := by
  rw [sub_eq_add_neg, ← g.varModulus_neg]; exact varModulus_add_le f (-g)

/-! #### Variation Binary Operations $f \dot{\vee} g$ and $f \dot{\wedge} g$ -/

/-- Variation join-like binary operation
$f \dot{\vee} g := \frac{1}{2}(f + g + |f - g|_{\mathcal{V}})$ on `BV x y hxy Y`. -/
noncomputable def varDotSup (f g : BV x y hxy Y) : BV x y hxy Y :=
  (2 : ℝ)⁻¹ • (f + g + (f - g).varModulus)

/-- Definitional unfolding of `BV.varDotSup`. -/
lemma varDotSup_def (f g : BV x y hxy Y) :
    f.varDotSup g = (2 : ℝ)⁻¹ • (f + g + (f - g).varModulus) := rfl

/-- Variation meet-like binary operation
$f \dot{\wedge} g := -((-f) \dot{\vee} (-g))$ on `BV x y hxy Y`. -/
noncomputable def varDotInf (f g : BV x y hxy Y) : BV x y hxy Y :=
  -((-f).varDotSup (-g))

/-- Definitional unfolding of `BV.varDotInf`. -/
lemma varDotInf_def (f g : BV x y hxy Y) :
    f.varDotInf g = -((-f).varDotSup (-g)) := rfl

/-- Explicit difference representation
$f \dot{\wedge} g = \frac{1}{2}(f + g - |f - g|_{\mathcal{V}})$. -/
theorem varDotInf_eq (f g : BV x y hxy Y) :
    f.varDotInf g = (2 : ℝ)⁻¹ • (f + g - (f - g).varModulus) := by
  rw [varDotInf_def, varDotSup_def]
  have hsub : -f - -g = -(f - g) := by abel
  rw [hsub, varModulus_neg, ← smul_neg]
  congr 1; abel

/-- Commutativity of `BV.varDotSup`. -/
theorem varDotSup_comm (f g : BV x y hxy Y) : f.varDotSup g = g.varDotSup f := by
  rw [varDotSup_def, varDotSup_def, add_comm f g]
  have hsub : g - f = -(f - g) := by abel
  rw [hsub, varModulus_neg]

/-- Commutativity of `BV.varDotInf`. -/
theorem varDotInf_comm (f g : BV x y hxy Y) : f.varDotInf g = g.varDotInf f := by
  rw [varDotInf_def, varDotInf_def, varDotSup_comm]

/-- Idempotence of `BV.varDotSup`. -/
@[simp]
theorem varDotSup_idem (f : BV x y hxy Y) : f.varDotSup f = f := by
  rw [varDotSup_def, sub_self, varModulus_zero, add_zero, ← two_smul ℝ f,
    inv_smul_smul₀ (two_ne_zero' ℝ)]

/-- Idempotence of `BV.varDotInf`. -/
@[simp]
theorem varDotInf_idem (f : BV x y hxy Y) : f.varDotInf f = f := by
  rw [varDotInf_def, varDotSup_idem, neg_neg]

/-- Upper-bound property $f \le_0 f \dot{\vee} g$ in the variation order. -/
theorem left_varLe_varDotSup (f g : BV x y hxy Y) : f.varLe (f.varDotSup g) := by
  rw [varLe_def]
  have hEq : f.varDotSup g - f = (2 : ℝ)⁻¹ • ((f - g).varModulus - (f - g)) := by
    rw [varDotSup_def, sub_eq_iff_eq_add]
    calc (2 : ℝ)⁻¹ • (f + g + (f - g).varModulus)
      _ = (2 : ℝ)⁻¹ • (((f - g).varModulus - (f - g)) + (2 : ℝ) • f) := by
          congr 1; rw [two_smul]; abel
      _ = (2 : ℝ)⁻¹ • ((f - g).varModulus - (f - g)) + f := by
          rw [smul_add, inv_smul_smul₀ (two_ne_zero' ℝ)]
  rw [hEq]
  exact smul_mem_monotoneCone (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
    (f - g).varModulus_sub_self_mem_monotoneCone

/-- Upper-bound property $g \le_0 f \dot{\vee} g$ in the variation order. -/
theorem right_varLe_varDotSup (f g : BV x y hxy Y) : g.varLe (f.varDotSup g) :=
  varDotSup_comm f g ▸ left_varLe_varDotSup g f

/-- Lower-bound property $f \dot{\wedge} g \le_0 f$ in the variation order. -/
theorem varDotInf_varLe_left (f g : BV x y hxy Y) : (f.varDotInf g).varLe f := by
  rw [varLe_def]
  have hEq : f - f.varDotInf g = (2 : ℝ)⁻¹ • ((f - g).varModulus + (f - g)) := by
    rw [varDotInf_eq, sub_eq_iff_eq_add]
    calc f
      _ = (2 : ℝ)⁻¹ • ((2 : ℝ) • f) := by rw [inv_smul_smul₀ (two_ne_zero' ℝ)]
      _ = (2 : ℝ)⁻¹ • (((f - g).varModulus + (f - g)) + (f + g - (f - g).varModulus)) := by
          congr 1; rw [two_smul]; abel
      _ = (2 : ℝ)⁻¹ • ((f - g).varModulus + (f - g)) +
            (2 : ℝ)⁻¹ • (f + g - (f - g).varModulus) := by
          rw [smul_add]
  rw [hEq]
  exact smul_mem_monotoneCone (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2))
    (f - g).varModulus_add_self_mem_monotoneCone

/-- Lower-bound property $f \dot{\wedge} g \le_0 g$ in the variation order. -/
theorem varDotInf_varLe_right (f g : BV x y hxy Y) : (f.varDotInf g).varLe g :=
  varDotInf_comm f g ▸ varDotInf_varLe_left g f

/-- Complete variation-order sandwich $f \dot{\wedge} g \le_0 f, g \le_0 f \dot{\vee} g$. -/
theorem varDotInf_varLe_and_varLe_varDotSup (f g : BV x y hxy Y) :
    (f.varDotInf g).varLe f ∧ (f.varDotInf g).varLe g ∧
      f.varLe (f.varDotSup g) ∧ g.varLe (f.varDotSup g) :=
  ⟨varDotInf_varLe_left f g, varDotInf_varLe_right f g,
   left_varLe_varDotSup f g, right_varLe_varDotSup f g⟩

end GeneralPartialOrder

section LinearOrderStrengthenings

variable {X : Type*} [LinearOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Over a linearly ordered domain `X`, $|f|_{\mathcal{V}}$ is the least upper bound of $\pm f$ in
the variation order $\le_0$: if $g \in \mathcal{BV}_0^+$ and $g \pm f \in \mathcal{BV}_0^+$, then
$|f|_{\mathcal{V}} \le_0 g$. -/
theorem varLe_varModulus_of_mem_monotoneCone_add_sub {f g : BV x y hxy Y}
    (hg : g ∈ monotoneCone hxy Y) (hadd : g + f ∈ monotoneCone hxy Y)
    (hsub : g - f ∈ monotoneCone hxy Y) : f.varModulus.varLe g := by
  refine ⟨sub_nonneg.mpr (varModulus_le_of_mem_monotoneCone_add_sub hg hadd hsub),
    fun z₁ z₂ hz ↦ sub_nonneg.mp ?_⟩
  have hEq_diff : (g - f.varModulus) z₂ - (g - f.varModulus) z₁ =
      (g z₂ - g z₁) - (f.variation z₂ - f.variation z₁) := by
    simp only [sub_apply, varModulus_apply_aos]; abel
  rw [hEq_diff, sub_nonneg]
  have hz' : z₁.1 ≤ z₂.1 := hz
  let fz₂ := Papers.arxiv_2302_11811.restrictLeft z₂.2.1 z₂.2.2 f
  have hfz₂ : IsBV (z₁.2.1.trans hz') fz₂ := f.isBV.restrictLeft
  have hadd_var := totalVar_eq_add (hxz := z₁.2.1) (hzy := hz') hfz₂
  have hL : Papers.arxiv_2302_11811.restrictLeft z₁.2.1 hz' fz₂ =
      Papers.arxiv_2302_11811.restrictLeft z₁.2.1 z₁.2.2 f :=
    funext fun w ↦ by
      rw [restrictLeft_apply (hxz := z₁.2.1) (hzy := hz'),
        restrictLeft_apply (hxz := z₁.2.1) (hzy := z₁.2.2)]
      exact restrictLeft_apply z₂.2.1 z₂.2.2 f ⟨w.1, w.2.1, w.2.2.trans hz'⟩
  have hv_sub : f.variation z₂ - f.variation z₁ =
      Papers.arxiv_2302_11811.totalVar hz'
        (Papers.arxiv_2302_11811.restrictRight z₁.2.1 hz' fz₂) := by
    rw [variation_apply, variation_apply, variationFun_def, variationFun_def, ← hL]
    exact sub_eq_of_eq_add' hadd_var
  rw [hv_sub]
  refine (hfz₂.restrictRight (hxz := z₁.2.1) (hzy := hz')).totalVar_le fun P ↦ ?_
  let gsub : Set.Icc z₁.1 z₂.1 → Y :=
    fun w ↦ g ⟨w.1, z₁.2.1.trans w.2.1, w.2.2.trans z₂.2.2⟩
  have htel : P.pairSum hz' (fun a b ↦ gsub b - gsub a) = g z₂ - g z₁ := by
    rw [P.pairSum_sub_telescope hz' gsub]
    have hr : gsub (rightPt hz') = g z₂ := congrArg g (Subtype.ext (coe_rightPt hz'))
    have hl : gsub (leftPt hz') = g z₁ := congrArg g (Subtype.ext (coe_leftPt hz'))
    rw [hr, hl]
  rw [Partition.sum_def, ← htel]
  refine P.pairSum_le_pairSum hz' fun a b hab ↦ ?_
  let a' : Set.Icc x y := ⟨a.1, z₁.2.1.trans a.2.1, a.2.2.trans z₂.2.2⟩
  let b' : Set.Icc x y := ⟨b.1, z₁.2.1.trans b.2.1, b.2.2.trans z₂.2.2⟩
  have hab' : a' ≤ b' := Subtype.mk_le_mk.mpr hab.le
  have h₁ : f b' - f a' ≤ g b' - g a' := by
    have hm := sub_nonneg.mpr (hsub.2 hab')
    have hEq : (g - f) b' - (g - f) a' = (g b' - g a') - (f b' - f a') := by
      simp only [sub_apply]; abel
    exact sub_nonneg.mp (hEq ▸ hm)
  have h₂ : -(f b' - f a') ≤ g b' - g a' := by
    have hm := sub_nonneg.mpr (hadd.2 hab')
    have hEq : (g + f) b' - (g + f) a' = (g b' - g a') - -(f b' - f a') := by
      simp only [add_apply]; abel
    exact sub_nonneg.mp (hEq ▸ hm)
  simp only [fz₂, restrictRight_apply, restrictLeft_apply, gsub, Abs.abs_eq_abs]
  exact abs_le'.mpr ⟨h₁, h₂⟩

/-- Over a linearly ordered domain `X`, $|f + g|_{\mathcal{V}} \le_0 |f|_{\mathcal{V}} +
|g|_{\mathcal{V}}$ in the variation order. -/
theorem varModulus_add_varLe (f g : BV x y hxy Y) :
    (f + g).varModulus.varLe (f.varModulus + g.varModulus) := by
  refine varLe_varModulus_of_mem_monotoneCone_add_sub
    ((monotoneCone hxy Y).add_mem f.varModulus_mem_monotoneCone g.varModulus_mem_monotoneCone)
    ?_ ?_
  · have hEq : f.varModulus + g.varModulus + (f + g) =
        (f.varModulus + f) + (g.varModulus + g) := by abel
    rw [hEq]
    exact (monotoneCone hxy Y).add_mem f.varModulus_add_self_mem_monotoneCone
      g.varModulus_add_self_mem_monotoneCone
  · have hEq : f.varModulus + g.varModulus - (f + g) =
        (f.varModulus - f) + (g.varModulus - g) := by abel
    rw [hEq]
    exact (monotoneCone hxy Y).add_mem f.varModulus_sub_self_mem_monotoneCone
      g.varModulus_sub_self_mem_monotoneCone

/-- Over a linearly ordered domain `X`, $|f - g|_{\mathcal{V}} \le_0 |f|_{\mathcal{V}} +
|g|_{\mathcal{V}}$ in the variation order. -/
theorem varModulus_sub_varLe (f g : BV x y hxy Y) :
    (f - g).varModulus.varLe (f.varModulus + g.varModulus) := by
  rw [sub_eq_add_neg, ← g.varModulus_neg]; exact varModulus_add_varLe f (-g)

end LinearOrderStrengthenings

end BV

namespace BVVarOrder

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}
  {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Binary operation $f \dot{\vee} g$ lifted to `BVVarOrder x y hxy Y`. -/
noncomputable def dotSup (f g : BVVarOrder x y hxy Y) : BVVarOrder x y hxy Y :=
  toVarOrder (f.ofVarOrder.varDotSup g.ofVarOrder)

/-- Binary operation $f \dot{\wedge} g$ lifted to `BVVarOrder x y hxy Y`. -/
noncomputable def dotInf (f g : BVVarOrder x y hxy Y) : BVVarOrder x y hxy Y :=
  toVarOrder (f.ofVarOrder.varDotInf g.ofVarOrder)

lemma dotSup_def (f g : BVVarOrder x y hxy Y) :
    f.dotSup g = toVarOrder (f.ofVarOrder.varDotSup g.ofVarOrder) := rfl

lemma dotInf_def (f g : BVVarOrder x y hxy Y) :
    f.dotInf g = toVarOrder (f.ofVarOrder.varDotInf g.ofVarOrder) := rfl

/-- Upper-bound property `f ≤ f.dotSup g` in `BVVarOrder x y hxy Y`. -/
theorem le_dotSup_left (f g : BVVarOrder x y hxy Y) : f ≤ f.dotSup g :=
  BV.left_varLe_varDotSup f.ofVarOrder g.ofVarOrder

/-- Upper-bound property `g ≤ f.dotSup g` in `BVVarOrder x y hxy Y`. -/
theorem le_dotSup_right (f g : BVVarOrder x y hxy Y) : g ≤ f.dotSup g :=
  BV.right_varLe_varDotSup f.ofVarOrder g.ofVarOrder

/-- Lower-bound property `f.dotInf g ≤ f` in `BVVarOrder x y hxy Y`. -/
theorem dotInf_le_left (f g : BVVarOrder x y hxy Y) : f.dotInf g ≤ f :=
  BV.varDotInf_varLe_left f.ofVarOrder g.ofVarOrder

/-- Lower-bound property `f.dotInf g ≤ g` in `BVVarOrder x y hxy Y`. -/
theorem dotInf_le_right (f g : BVVarOrder x y hxy Y) : f.dotInf g ≤ g :=
  BV.varDotInf_varLe_right f.ofVarOrder g.ofVarOrder

end BVVarOrder

/-! ### Counterexample to the Reversed Orthogonality Condition $h - g \in \mathcal{BV}_0^+$ -/

/-- On $[0, 1] \subseteq \mathbb{R}$ with $\mathbb{Y} = \mathbb{R}$, there exist
$f, g, h \in \mathcal{BV}_0^+$ satisfying $|f - g|_{\mathcal{V}} = f + g$ and
$h - g \in \mathcal{BV}_0^+$ ($g \le_0 h$), yet $|f - h|_{\mathcal{V}} \ne f + h$
(for instance $f = 1$, $g(t) = t$, $h(t) = 1 + t$). -/
theorem not_varModulus_orth_of_sub_mem_monotoneCone :
    ∃ f g h : BV (0 : ℝ) 1 zero_le_one ℝ,
      f ∈ BV.monotoneCone zero_le_one ℝ ∧
      g ∈ BV.monotoneCone zero_le_one ℝ ∧
      h ∈ BV.monotoneCone zero_le_one ℝ ∧
      (f - g).varModulus = f + g ∧
      h - g ∈ BV.monotoneCone zero_le_one ℝ ∧
      (f - h).varModulus ≠ f + h := by
  let f : BV (0 : ℝ) 1 zero_le_one ℝ := constBV zero_le_one 1
  let g : BV (0 : ℝ) 1 zero_le_one ℝ := BV.ofMonotone zero_le_one fun a b hab ↦ hab
  let h : BV (0 : ℝ) 1 zero_le_one ℝ := f + g
  have hf : f ∈ BV.monotoneCone zero_le_one ℝ :=
    BV.constBV_mem_monotoneCone_iff.mpr zero_le_one
  have hg : g ∈ BV.monotoneCone zero_le_one ℝ := ⟨fun z ↦ z.2.1, fun a b hab ↦ hab⟩
  have hh : h ∈ BV.monotoneCone zero_le_one ℝ := (BV.monotoneCone zero_le_one ℝ).add_mem hf hg
  have hanti : Antitone (f - g : Set.Icc (0 : ℝ) 1 → ℝ) := fun a b hab ↦ by
    change (1 : ℝ) - b.1 ≤ 1 - a.1; linarith [show a.1 ≤ b.1 from hab]
  have horth : (f - g).varModulus = f + g := by
    ext z
    rw [BV.toFun_eq_coe, BV.toFun_eq_coe, BV.varModulus_apply, BV.coe_sub,
      variationFun_eq_sub_of_antitone hanti z]
    change _root_.abs ((1 : ℝ) - 0) + ((1 - 0) - (1 - z.1)) = 1 + z.1
    rw [sub_zero, abs_of_pos zero_lt_one]; ring
  have hhg : h - g ∈ BV.monotoneCone zero_le_one ℝ := by
    have hEq : h - g = f := add_sub_cancel_right f g
    rwa [hEq]
  refine ⟨f, g, h, hf, hg, hh, horth, hhg, fun hbad ↦ ?_⟩
  have hsub : f - h = -g := by simp only [h]; abel
  rw [hsub, BV.varModulus_neg, BV.varModulus_eq_self_of_mem_monotoneCone hg] at hbad
  have hx := congrArg (fun u : BV (0 : ℝ) 1 zero_le_one ℝ ↦ u (leftPt zero_le_one)) hbad
  change (0 : ℝ) = 1 + (1 + 0) at hx
  norm_num at hx

end VariationModulus

/-! ### Infimum Supremum-Gauge Norm and Ordered Normed Space Structure -/

section VarSupGaugeNorm

variable {X : Type*} [PartialOrder X] {x y : X} {hxy : x ≤ y}

namespace BV

section GaugeDefs

variable {Y : Type*} [SeminormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Supremum-gauge set
$\{\|g\|_\infty \mid g \in \mathcal{BV}_0^+,\, g + f \in \mathcal{BV}_0^+,\,
g - f \in \mathcal{BV}_0^+\}$ associated to `f : BV x y hxy Y`. -/
def varSupGaugeSet (f : BV x y hxy Y) : Set ℝ :=
  Set.ofPred fun r : ℝ ↦ ∃ g ∈ monotoneCone hxy Y,
    g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.supNorm

/-- Definitional unfolding of `BV.varSupGaugeSet`. -/
lemma varSupGaugeSet_def (f : BV x y hxy Y) :
    f.varSupGaugeSet = Set.ofPred fun r : ℝ ↦ ∃ g ∈ monotoneCone hxy Y,
      g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.supNorm := rfl

@[simp, grind =]
lemma mem_varSupGaugeSet_iff {f : BV x y hxy Y} {r : ℝ} :
    r ∈ f.varSupGaugeSet ↔ ∃ g ∈ monotoneCone hxy Y,
      g + f ∈ monotoneCone hxy Y ∧ g - f ∈ monotoneCone hxy Y ∧ r = g.supNorm := Iff.rfl

/-- Infimum supremum-gauge norm
$\|f\| := \inf_{g \in \mathcal{BV}_0^+} \{\|g\|_\infty \mid g \pm f \in \mathcal{BV}_0^+\}$. -/
noncomputable def varSupGaugeNorm (f : BV x y hxy Y) : ℝ :=
  sInf f.varSupGaugeSet

/-- Definitional unfolding of `BV.varSupGaugeNorm`. -/
lemma varSupGaugeNorm_def (f : BV x y hxy Y) :
    f.varSupGaugeNorm = sInf f.varSupGaugeSet := rfl

/-- `f.varModulus.supNorm` belongs to `f.varSupGaugeSet`. -/
theorem varModulus_supNorm_mem_varSupGaugeSet (f : BV x y hxy Y) :
    f.varModulus.supNorm ∈ f.varSupGaugeSet :=
  ⟨f.varModulus, f.varModulus_mem_monotoneCone, f.varModulus_add_self_mem_monotoneCone,
   f.varModulus_sub_self_mem_monotoneCone, rfl⟩

/-- Nonemptiness of `BV.varSupGaugeSet` (witnessed at `g = f.varModulus`). -/
theorem nonempty_varSupGaugeSet (f : BV x y hxy Y) : f.varSupGaugeSet.Nonempty :=
  ⟨f.varModulus.supNorm, f.varModulus_supNorm_mem_varSupGaugeSet⟩

end GaugeDefs

section SolidGaugeAPI

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Lower-bound guard: `f.varSupGaugeSet` is bounded below by `0`. -/
theorem bddBelow_varSupGaugeSet (f : BV x y hxy Y) : BddBelow f.varSupGaugeSet :=
  ⟨0, by rintro _ ⟨g, _, _, _, rfl⟩; exact g.supNorm_nonneg⟩

/-- Exact attainment of the infimum supremum-gauge norm at `f.varModulus`:
$\inf_{g \in \mathcal{BV}_0^+, g \pm f \in \mathcal{BV}_0^+} \|g\|_\infty =
\||f|_{\mathcal{V}}\|_\infty$. -/
theorem varSupGaugeNorm_eq_supNorm_varModulus (f : BV x y hxy Y) :
    f.varSupGaugeNorm = f.varModulus.supNorm :=
  le_antisymm
    (csInf_le f.bddBelow_varSupGaugeSet f.varModulus_supNorm_mem_varSupGaugeSet)
    (le_csInf f.nonempty_varSupGaugeSet <| by
      rintro _ ⟨g, hg, hadd, hsub, rfl⟩
      exact supNorm_mono_of_nonneg f.varModulus_nonneg
        (varModulus_le_of_mem_monotoneCone_add_sub hg hadd hsub))

/-- Closed-form endpoint formula
`f.varSupGaugeNorm = ‖|f (leftPt hxy)| + f.totalVar‖`. -/
theorem varSupGaugeNorm_eq_norm_abs_leftPt_add_totalVar (f : BV x y hxy Y) :
    f.varSupGaugeNorm = ‖|f (leftPt hxy)| + f.totalVar‖ := by
  rw [f.varSupGaugeNorm_eq_supNorm_varModulus,
    supNorm_eq_norm_rightPt_of_nonneg_of_monotone f.varModulus_nonneg f.monotone_varModulus,
    f.varModulus_rightPt]

/-- Nonnegativity of `BV.varSupGaugeNorm`. -/
theorem varSupGaugeNorm_nonneg (f : BV x y hxy Y) : 0 ≤ f.varSupGaugeNorm := by
  rw [f.varSupGaugeNorm_eq_supNorm_varModulus]; exact f.varModulus.supNorm_nonneg

@[simp]
theorem varSupGaugeNorm_zero : (0 : BV x y hxy Y).varSupGaugeNorm = 0 := by
  rw [varSupGaugeNorm_eq_supNorm_varModulus, varModulus_zero, supNorm_zero]

@[simp]
theorem varSupGaugeNorm_neg (f : BV x y hxy Y) :
    (-f).varSupGaugeNorm = f.varSupGaugeNorm := by
  rw [varSupGaugeNorm_eq_supNorm_varModulus, varModulus_neg,
    ← varSupGaugeNorm_eq_supNorm_varModulus]

/-- Absolute scalar homogeneity of `BV.varSupGaugeNorm`. -/
theorem varSupGaugeNorm_smul (α : ℝ) (f : BV x y hxy Y) :
    (α • f).varSupGaugeNorm = _root_.abs α * f.varSupGaugeNorm := by
  rw [varSupGaugeNorm_eq_supNorm_varModulus, varModulus_smul, supNorm_smul, abs_abs,
    ← varSupGaugeNorm_eq_supNorm_varModulus]

/-- Triangle inequality for `BV.varSupGaugeNorm`. -/
theorem varSupGaugeNorm_add_le (f g : BV x y hxy Y) :
    (f + g).varSupGaugeNorm ≤ f.varSupGaugeNorm + g.varSupGaugeNorm := by
  rw [varSupGaugeNorm_eq_supNorm_varModulus, varSupGaugeNorm_eq_supNorm_varModulus,
    varSupGaugeNorm_eq_supNorm_varModulus]
  exact (supNorm_mono_of_nonneg (f + g).varModulus_nonneg (varModulus_add_le f g)).trans
    (f.varModulus.supNorm_add_le g.varModulus)

/-- Positive definiteness of `BV.varSupGaugeNorm`: `f.varSupGaugeNorm = 0 ↔ f = 0`. -/
@[simp]
theorem varSupGaugeNorm_eq_zero_iff {f : BV x y hxy Y} :
    f.varSupGaugeNorm = 0 ↔ f = 0 := by
  rw [varSupGaugeNorm_eq_supNorm_varModulus, supNorm_eq_zero_iff, varModulus_eq_zero_iff]

/-- Pointwise evaluation is bounded by `BV.varSupGaugeNorm`: `‖f z‖ ≤ f.varSupGaugeNorm`. -/
theorem norm_apply_le_varSupGaugeNorm (f : BV x y hxy Y) (z : Set.Icc x y) :
    ‖f z‖ ≤ f.varSupGaugeNorm := by
  rw [f.varSupGaugeNorm_eq_norm_abs_leftPt_add_totalVar]
  exact f.norm_apply_le_norm_abs_leftPt_add_totalVar z

/-- Supremum norm domination `f.supNorm ≤ f.varSupGaugeNorm`. -/
theorem supNorm_le_varSupGaugeNorm (f : BV x y hxy Y) :
    f.supNorm ≤ f.varSupGaugeNorm :=
  supNorm_le_iff.mpr f.norm_apply_le_varSupGaugeNorm

/-- On $\mathcal{BV}_0^+$, `BV.varSupGaugeNorm` agrees with `BV.supNorm`. -/
theorem varSupGaugeNorm_eq_supNorm_of_mem_monotoneCone {f : BV x y hxy Y}
    (hf : f ∈ monotoneCone hxy Y) : f.varSupGaugeNorm = f.supNorm := by
  rw [f.varSupGaugeNorm_eq_supNorm_varModulus, varModulus_eq_self_of_mem_monotoneCone hf]

end SolidGaugeAPI

end BV

/-! ### Canonical Normed Carrier `BVVarSupGauge` Equipped with $\le_0$ and `varSupGaugeNorm` -/

/-- Canonical ordered normed carrier equipping `BV x y hxy Y` with the variation partial order
$\le_0$ and the infimum supremum-gauge norm `BV.varSupGaugeNorm`. -/
@[ext]
structure BVVarSupGauge (x y : X) (hxy : x ≤ y) (Y : Type*) [AddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y] where
  /-- Underlying bounded-variation function in `BV x y hxy Y`. -/
  ofVarSupGauge : BV x y hxy Y

namespace BVVarSupGauge

section AlgebraAndOrder

variable {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [Module ℝ Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]

/-- Wrap `f : BV x y hxy Y` into `BVVarSupGauge x y hxy Y`. -/
def toVarSupGauge (f : BV x y hxy Y) : BVVarSupGauge x y hxy Y := ⟨f⟩

@[simp] lemma ofVarSupGauge_toVarSupGauge (f : BV x y hxy Y) :
    (toVarSupGauge f).ofVarSupGauge = f := rfl
@[simp] lemma toVarSupGauge_ofVarSupGauge (f : BVVarSupGauge x y hxy Y) :
    toVarSupGauge f.ofVarSupGauge = f := rfl

/-- Pointwise function coercion on `BVVarSupGauge x y hxy Y`. -/
instance instFunLike : FunLike (BVVarSupGauge x y hxy Y) (Set.Icc x y) Y where
  coe f := f.ofVarSupGauge
  coe_injective _ _ h := BVVarSupGauge.ext (BV.ext h)

@[simp] lemma coe_toVarSupGauge (f : BV x y hxy Y) :
    ((toVarSupGauge f : BVVarSupGauge x y hxy Y) : Set.Icc x y → Y) = f := rfl
@[simp] lemma toVarSupGauge_apply (f : BV x y hxy Y) (z : Set.Icc x y) :
    toVarSupGauge f z = f z := rfl
@[simp] lemma ofVarSupGauge_apply (f : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) :
    f.ofVarSupGauge z = f z := rfl

/-- Pointwise additive group structure on `BVVarSupGauge x y hxy Y`. -/
instance instAddCommGroup : AddCommGroup (BVVarSupGauge x y hxy Y) :=
  let _ : Zero (BVVarSupGauge x y hxy Y) := ⟨⟨0⟩⟩
  let _ : Add (BVVarSupGauge x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarSupGauge + g.ofVarSupGauge⟩⟩
  let _ : Neg (BVVarSupGauge x y hxy Y) := ⟨fun f ↦ ⟨-f.ofVarSupGauge⟩⟩
  let _ : Sub (BVVarSupGauge x y hxy Y) := ⟨fun f g ↦ ⟨f.ofVarSupGauge - g.ofVarSupGauge⟩⟩
  let _ : SMul ℕ (BVVarSupGauge x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarSupGauge⟩⟩
  let _ : SMul ℤ (BVVarSupGauge x y hxy Y) := ⟨fun n f ↦ ⟨n • f.ofVarSupGauge⟩⟩
  Function.Injective.addCommGroup ofVarSupGauge (fun _ _ ↦ BVVarSupGauge.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise real vector-space structure on `BVVarSupGauge x y hxy Y`. -/
instance instModuleReal : Module ℝ (BVVarSupGauge x y hxy Y) :=
  let _ : SMul ℝ (BVVarSupGauge x y hxy Y) := ⟨fun α f ↦ ⟨α • f.ofVarSupGauge⟩⟩
  Function.Injective.module ℝ ⟨⟨ofVarSupGauge, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ BVVarSupGauge.ext)
    fun _ _ ↦ rfl

@[simp] lemma ofVarSupGauge_zero : (0 : BVVarSupGauge x y hxy Y).ofVarSupGauge = 0 := rfl
@[simp] lemma ofVarSupGauge_add (f g : BVVarSupGauge x y hxy Y) :
    (f + g).ofVarSupGauge = f.ofVarSupGauge + g.ofVarSupGauge := rfl
@[simp] lemma ofVarSupGauge_neg (f : BVVarSupGauge x y hxy Y) :
    (-f).ofVarSupGauge = -f.ofVarSupGauge := rfl
@[simp] lemma ofVarSupGauge_sub (f g : BVVarSupGauge x y hxy Y) :
    (f - g).ofVarSupGauge = f.ofVarSupGauge - g.ofVarSupGauge := rfl
@[simp] lemma ofVarSupGauge_smul (α : ℝ) (f : BVVarSupGauge x y hxy Y) :
    (α • f).ofVarSupGauge = α • f.ofVarSupGauge := rfl

@[simp] lemma toVarSupGauge_zero : toVarSupGauge (0 : BV x y hxy Y) = 0 := rfl
@[simp] lemma toVarSupGauge_add (f g : BV x y hxy Y) :
    toVarSupGauge (f + g) = toVarSupGauge f + toVarSupGauge g := rfl
@[simp] lemma toVarSupGauge_neg (f : BV x y hxy Y) :
    toVarSupGauge (-f) = -toVarSupGauge f := rfl
@[simp] lemma toVarSupGauge_sub (f g : BV x y hxy Y) :
    toVarSupGauge (f - g) = toVarSupGauge f - toVarSupGauge g := rfl
@[simp] lemma toVarSupGauge_smul (α : ℝ) (f : BV x y hxy Y) :
    toVarSupGauge (α • f) = α • toVarSupGauge f := rfl

@[simp] lemma zero_apply (z : Set.Icc x y) : (0 : BVVarSupGauge x y hxy Y) z = 0 := rfl
@[simp] lemma add_apply (f g : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) :
    (f + g) z = f z + g z := rfl
@[simp] lemma neg_apply (f : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) : (-f) z = -f z := rfl
@[simp] lemma sub_apply (f g : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) :
    (f - g) z = f z - g z := rfl
@[simp] lemma smul_apply (α : ℝ) (f : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) :
    (α • f) z = α • f z := rfl

/-- Variation partial order $\le_0$ on `BVVarSupGauge x y hxy Y`. -/
instance instPartialOrder : PartialOrder (BVVarSupGauge x y hxy Y) where
  le f g := f.ofVarSupGauge.varLe g.ofVarSupGauge
  le_refl f := BV.varLe_refl f.ofVarSupGauge
  le_trans _ _ _ h₁₂ h₂₃ := BV.varLe_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := BVVarSupGauge.ext (BV.varLe_antisymm h₁₂ h₂₁)

@[simp, grind =]
lemma le_iff_varLe {f g : BVVarSupGauge x y hxy Y} :
    f ≤ g ↔ f.ofVarSupGauge.varLe g.ofVarSupGauge := Iff.rfl

lemma nonneg_iff_mem_monotoneCone {f : BVVarSupGauge x y hxy Y} :
    0 ≤ f ↔ f.ofVarSupGauge ∈ BV.monotoneCone hxy Y :=
  BV.zero_varLe_iff

/-- Translation-invariant ordered additive group structure on `BVVarSupGauge x y hxy Y`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (BVVarSupGauge x y hxy Y) where
  add_le_add_left _ _ hfg c := BV.varLe_add_right hfg c.ofVarSupGauge

/-- Nonnegative real scalar monotonicity on `BVVarSupGauge x y hxy Y`. -/
instance instPosSMulMonoReal : PosSMulMono ℝ (BVVarSupGauge x y hxy Y) where
  smul_le_smul_of_nonneg_left _ hα _ _ hfg := BV.smul_varLe_smul_of_nonneg hα hfg

end AlgebraAndOrder

section NormedStructure

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [VectorLattice.IsDedekindComplete Y]
  [HasSolidNorm Y]

/-- Additive group norm on `BVVarSupGauge x y hxy Y` given by `BV.varSupGaugeNorm`. -/
noncomputable def varSupGaugeAddGroupNorm : AddGroupNorm (BVVarSupGauge x y hxy Y) where
  toFun f := f.ofVarSupGauge.varSupGaugeNorm
  map_zero' := by exact BV.varSupGaugeNorm_zero
  add_le' f g := by exact f.ofVarSupGauge.varSupGaugeNorm_add_le g.ofVarSupGauge
  neg' f := by exact f.ofVarSupGauge.varSupGaugeNorm_neg
  eq_zero_of_map_eq_zero' f hf := by
    exact BVVarSupGauge.ext (BV.varSupGaugeNorm_eq_zero_iff.mp hf)

/-- Normed additive group structure on `BVVarSupGauge x y hxy Y` via `BV.varSupGaugeNorm`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BVVarSupGauge x y hxy Y) :=
  (varSupGaugeAddGroupNorm (hxy := hxy) (Y := Y)).toNormedAddCommGroup

/-- Definitional unfolding of the norm on `BVVarSupGauge x y hxy Y`. -/
lemma norm_def (f : BVVarSupGauge x y hxy Y) : ‖f‖ = f.ofVarSupGauge.varSupGaugeNorm := rfl

@[simp]
lemma norm_toVarSupGauge (f : BV x y hxy Y) : ‖toVarSupGauge f‖ = f.varSupGaugeNorm := rfl

/-- Normed real vector-space structure on `BVVarSupGauge x y hxy Y`. -/
instance instNormedSpace : NormedSpace ℝ (BVVarSupGauge x y hxy Y) where
  norm_smul_le α f := by
    rw [norm_def, norm_def, ofVarSupGauge_smul, Real.norm_eq_abs,
      f.ofVarSupGauge.varSupGaugeNorm_smul]

/-- Pointwise evaluation bound `‖f z‖ ≤ ‖f‖` on `BVVarSupGauge x y hxy Y`. -/
theorem norm_apply_le (f : BVVarSupGauge x y hxy Y) (z : Set.Icc x y) : ‖f z‖ ≤ ‖f‖ :=
  f.ofVarSupGauge.norm_apply_le_varSupGaugeNorm z

/-- Continuity of point evaluation `f ↦ f z` on `BVVarSupGauge x y hxy Y`. -/
theorem continuous_apply (z : Set.Icc x y) :
    Continuous (fun f : BVVarSupGauge x y hxy Y ↦ f z) :=
  Metric.continuous_iff.mpr fun f ε hε ↦
    ⟨ε, hε, fun {g} hg ↦ by
      rw [dist_eq_norm, ← sub_apply]
      exact (norm_apply_le (g - f) z).trans_lt (dist_eq_norm g f ▸ hg)⟩

/-- Equipped with the variation partial order $\le_0$ and the infimum supremum-gauge norm
`BV.varSupGaugeNorm`, `BVVarSupGauge x y hxy Y` forms an ordered normed space. -/
instance instIsOrderedNormedSpace : IsOrderedNormedSpace (BVVarSupGauge x y hxy Y) where
  isClosed_nonneg := by
    have hY : IsClosed (Set.ofPred fun w : Y ↦ 0 ≤ w) :=
      (IsOrderedNormedSpace.of_hasSolidNorm Y).isClosed_nonneg
    have hEq : (Set.ofPred fun f : BVVarSupGauge x y hxy Y ↦ 0 ≤ f) =
        (⋂ z : Set.Icc x y, Set.ofPred fun f : BVVarSupGauge x y hxy Y ↦ 0 ≤ f z) ∩
          (⋂ z₁ : Set.Icc x y, ⋂ z₂ : Set.Icc x y, ⋂ _ : z₁ ≤ z₂,
            Set.ofPred fun f : BVVarSupGauge x y hxy Y ↦ 0 ≤ f z₂ - f z₁) := by
      ext f
      simp only [Set.mem_ofPred_eq, nonneg_iff_mem_monotoneCone, BV.mem_monotoneCone_iff,
        BV.le_iff_apply, BV.zero_apply, Monotone, Set.mem_inter_iff, Set.mem_iInter,
        ofVarSupGauge_apply, sub_nonneg]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter fun z ↦ hY.preimage (continuous_apply z))
      (isClosed_iInter fun z₁ ↦ isClosed_iInter fun z₂ ↦ isClosed_iInter fun _ ↦
        hY.preimage ((continuous_apply z₂).sub (continuous_apply z₁)))
  norm_mono_of_nonneg f g hf hfg := by
    have hg : 0 ≤ g := hf.trans hfg
    rw [norm_def, norm_def,
      BV.varSupGaugeNorm_eq_supNorm_of_mem_monotoneCone (nonneg_iff_mem_monotoneCone.mp hf),
      BV.varSupGaugeNorm_eq_supNorm_of_mem_monotoneCone (nonneg_iff_mem_monotoneCone.mp hg)]
    exact BV.supNorm_mono_of_nonneg (nonneg_iff_mem_monotoneCone.mp hf).1 (BV.le_of_varLe hfg)

end NormedStructure

end BVVarSupGauge

end VarSupGaugeNorm

end Papers.arxiv_2302_11811
