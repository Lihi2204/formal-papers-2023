module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearDimension
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Projection
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Definitions for Non-Unital Generalized Tracially Approximated $C^*$-Algebras

Formalizes the definitions from Sections 1 and 2 of George A. Elliott, Qingzhai Fan, and
Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras* (`arXiv:2310.12548`):

- `ApproxMemSubalgebra` ($x \in_\varepsilon B$): metric $\varepsilon$-membership in a subalgebra.
- `InWTA`: weakly tracially approximable simple unital $C^*$-algebras
  $\mathrm{WTA}\Omega$.
- `InGTA`: generalized tracially approximable simple $C^*$-algebras
  $\mathrm{gTA}\Omega$.
- `HasPropertySP`: property $\mathrm{SP}$ (every non-zero hereditary $C^*$-subalgebra contains a
  non-zero $*$-projection).
- `StabilizedPos`, `StabCuntzSubequiv`, `StabCuntzEquiv`, `padToMatrix`, `blockDiagMatrix`,
  `repeatBlockMatrix`: stabilized matrix positive elements $\mathrm{M}_\infty(A)_+$ and Cuntz
  comparison in $\mathrm{M}_\infty(A)$.
- `IsPurelyPositive`, `IsStablyFinite`: purely positive elements and stably finite $C^*$-algebras.
- `IsAlmostDivisible`: $m$-almost divisibility.
- `IsWeaklyAlmostDivisible`: weak $(n, m)$-almost divisibility.
- `IsUnitalTraciallyZAbsorbing`, `IsTraciallyZAbsorbing`:
  tracial $\mathcal{Z}$-absorption in the unital and general simple settings.
- `HasUnitalTracialNuclearDimensionLe`,
  `HasSecondTracialNuclearDimensionLe`: tracial nuclear dimensions
  (complementing `CStarAlgebra.HasNuclearDimensionLe` for `\label{def:2.7}`).

## Main declarations

- `Papers.arxiv_2310_12548.ApproxMemSubalgebra`
- `Papers.arxiv_2310_12548.InWTA`, `Papers.arxiv_2310_12548.InGTA`
- `Papers.arxiv_2310_12548.HasPropertySP`, `Papers.arxiv_2310_12548.IsNonElementarySimple`
- `Papers.arxiv_2310_12548.StabilizedPos`, `Papers.arxiv_2310_12548.StabCuntzSubequiv`,
  `Papers.arxiv_2310_12548.StabCuntzEquiv`
- `Papers.arxiv_2310_12548.IsAlmostDivisible`,
  `Papers.arxiv_2310_12548.IsWeaklyAlmostDivisible`
- `Papers.arxiv_2310_12548.IsUnitalTraciallyZAbsorbing`,
  `Papers.arxiv_2310_12548.IsTraciallyZAbsorbing`
- `Papers.arxiv_2310_12548.HasUnitalTracialNuclearDimensionLe`,
  `Papers.arxiv_2310_12548.HasSecondTracialNuclearDimensionLe`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{def:1.1}`: `InWTA`
  - `\label{def:1.2}`: `InGTA`
  - Section 2 (property SP, $\mathrm{M}_\infty(A)_+$, purely positive, stably finite):
    `HasPropertySP`, `StabilizedPos`, `StabCuntzSubequiv`, `StabCuntzEquiv`,
    `IsPurelyPositive`, `IsStablyFinite`
  - `\label{def:2.3}`: `IsAlmostDivisible`
  - `\label{def:2.4}`: `IsWeaklyAlmostDivisible`
  - `\label{def:2.5}`: `IsUnitalTraciallyZAbsorbing`
  - `\label{def:2.6}`: `IsTraciallyZAbsorbing`
  - `\label{def:2.7}`: `CStarAlgebra.HasNuclearDimensionLe`
  - `\label{def:2.20}`: `HasUnitalTracialNuclearDimensionLe`
  - `\label{def:2.8}`: `HasSecondTracialNuclearDimensionLe`
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix

namespace Papers.arxiv_2310_12548

/-! ### Subalgebra Order and Metric $\varepsilon$-Approximation -/

section SubalgebraOrder

/-- A norm-closed non-unital $*$-subalgebra of a `StarOrderedRing` $C^*$-algebra inherits
`StarOrderedRing` from the subtype partial order. -/
scoped instance instStarOrderedRingNonUnitalStarSubalgebra {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (B : Set A)] : StarOrderedRing B :=
  .of_nonneg_iff' add_le_add_right fun x ↦ by
    refine ⟨fun (hx : 0 ≤ (x : A)) ↦ ?_, fun ⟨s, hs⟩ ↦
      show 0 ≤ (x : A) from (congrArg Subtype.val hs) ▸ star_mul_self_nonneg (s : A)⟩
    have hx_sub : (x : A) ∈ B := x.2
    refine ⟨⟨CFC.sqrt (x : A), cfcₙ_nnreal_mem NNReal.sqrt hx_sub⟩, Subtype.ext ?_⟩
    change (x : A) = star (CFC.sqrt (x : A)) * CFC.sqrt (x : A)
    rw [(CFC.sqrt_nonneg (x : A)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (x : A) hx]

/-- Construct a unital `CStarAlgebra` structure on a closed non-unital $*$-subalgebra `B ≤ A`
whose multiplicative identity is an element `p ∈ B`. -/
@[instance_reducible]
noncomputable def cstarAlgebraOfUnitProj {A : Type*} [NonUnitalCStarAlgebra A]
    (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)] {p : A}
    (hpB : p ∈ B) (hp_left : ∀ b ∈ B, p * b = b) (hp_right : ∀ b ∈ B, b * p = b) :
    CStarAlgebra B :=
  let _ : NonUnitalCStarAlgebra B := NonUnitalStarSubalgebra.nonUnitalCStarAlgebra B
  let _ : One B := ⟨⟨p, hpB⟩⟩
  let _ : Ring B :=
    { __ := (inferInstance : NonUnitalRing B)
      __ := (inferInstance : One B)
      one_mul := fun x ↦ Subtype.ext (hp_left x x.2)
      mul_one := fun x ↦ Subtype.ext (hp_right x x.2) }
  let _ : NormedRing B :=
    { __ := (inferInstance : Ring B)
      __ := (inferInstance : NonUnitalNormedRing B) }
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  let _ : NormedAlgebra ℂ B :=
    { __ := (inferInstance : Algebra ℂ B)
      norm_smul_le := norm_smul_le }
  { __ := (inferInstance : NormedRing B)
    __ := (inferInstance : NormedAlgebra ℂ B)
    __ := (inferInstance : NonUnitalCStarAlgebra B) }

/-- `StarOrderedRing` structure on a closed non-unital $*$-subalgebra `B ≤ A` equipped with
`cstarAlgebraOfUnitProj`. -/
theorem starOrderedRingOfUnitProj {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)] {p : A}
    (hpB : p ∈ B) (hp_left : ∀ b ∈ B, p * b = b) (hp_right : ∀ b ∈ B, b * p = b) :
    @StarOrderedRing B
      (@cstarAlgebraOfUnitProj A _ B _ p hpB hp_left hp_right).toNonUnitalSemiring
      _
      (@cstarAlgebraOfUnitProj A _ B _ p hpB hp_left hp_right).toStarRing :=
  let _ := @cstarAlgebraOfUnitProj A _ B _ p hpB hp_left hp_right
  .of_nonneg_iff' add_le_add_right fun x ↦ by
    refine ⟨fun (hx : 0 ≤ (x : A)) ↦ ?_, fun ⟨s, hs⟩ ↦
      show 0 ≤ (x : A) from (congrArg Subtype.val hs) ▸ star_mul_self_nonneg (s : A)⟩
    have hx_sub : (x : A) ∈ B := x.2
    refine ⟨⟨CFC.sqrt (x : A), cfcₙ_nnreal_mem NNReal.sqrt hx_sub⟩, Subtype.ext ?_⟩
    change (x : A) = star (CFC.sqrt (x : A)) * CFC.sqrt (x : A)
    rw [(CFC.sqrt_nonneg (x : A)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (x : A) hx]

/-- Metric $\varepsilon$-membership $x \in_\varepsilon S$: there exists $b \in S$ with
$\|x - b\| < \varepsilon$. -/
def ApproxMemSubalgebra {A : Type*} [SeminormedAddCommGroup A] (x : A) (ε : ℝ) (S : Set A) : Prop :=
  ∃ b ∈ S, ‖x - b‖ < ε

/-- Definitional unfolding of `ApproxMemSubalgebra`. -/
lemma approxMemSubalgebra_def {A : Type*} [SeminormedAddCommGroup A] (x : A) (ε : ℝ) (S : Set A) :
    ApproxMemSubalgebra x ε S = ∃ b ∈ S, ‖x - b‖ < ε := rfl

/-- Characterization of `ApproxMemSubalgebra`. -/
@[simp, grind =] lemma approxMemSubalgebra_iff {A : Type*} [SeminormedAddCommGroup A]
    {x : A} {ε : ℝ} {S : Set A} :
    ApproxMemSubalgebra x ε S ↔ ∃ b ∈ S, ‖x - b‖ < ε := Iff.rfl

/-- Exact membership implies $\varepsilon$-membership for every $\varepsilon > 0$. -/
lemma ApproxMemSubalgebra.of_mem {A : Type*} [SeminormedAddCommGroup A] {x : A} {S : Set A}
    (hx : x ∈ S) {ε : ℝ} (hε : 0 < ε) : ApproxMemSubalgebra x ε S :=
  ⟨x, hx, by simpa using hε⟩

/-- Monotonicity of `ApproxMemSubalgebra` in the tolerance $\varepsilon$. -/
lemma ApproxMemSubalgebra.mono {A : Type*} [SeminormedAddCommGroup A] {x : A} {S : Set A}
    {ε₁ ε₂ : ℝ} (h : ApproxMemSubalgebra x ε₁ S) (h₁₂ : ε₁ ≤ ε₂) :
    ApproxMemSubalgebra x ε₂ S := by
  obtain ⟨b, hb, hxb⟩ := h
  exact ⟨b, hb, hxb.trans_le h₁₂⟩

end SubalgebraOrder

/-! ### Weak and Generalized Tracial Approximation (`WTA Ω` and `gTA Ω`) -/

section TracialApproximation

universe u

/-- A class of unital $C^*$-algebras in universe `u`. -/
abbrev UnitalCStarClass :=
  ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop

/-- A class of (not necessarily unital) $C^*$-algebras in universe `u`. -/
abbrev NonUnitalCStarClass :=
  ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop

/-- Lift a class `Ω` of unital $C^*$-algebras to the class of $C^*$-algebras admitting a unital
$C^*$-algebra structure belonging to `Ω`. -/
def UnitalCStarClass.toNonUnital (Ω : UnitalCStarClass.{u}) : NonUnitalCStarClass.{u} :=
  fun B instNU _ _ ↦ ∃ (hC : CStarAlgebra B)
    (hSO : @StarOrderedRing B hC.toNonUnitalSemiring _ hC.toStarRing),
    hC.toNonUnitalCStarAlgebra = instNU ∧ @Ω B hC _ hSO

/-- **Definition 1.1 (`\label{def:1.1}`, Elliott–Fan–Fang)**: A simple unital $C^*$-algebra $A$
belongs to $\mathrm{WTA}\Omega$ if for every $\varepsilon > 0$, finite subset $F \subseteq A$, and
nonzero $a \in A_+$, there exist a $*$-projection $p \in A$, an element $g \in A$ with
$0 \le g \le 1$, and a closed unital $C^*$-subalgebra $B \subseteq A$ with $g \in B$, $1_B = p$,
and $B \in \Omega$ satisfying conditions (1)–(4). -/
def InWTA (Ω : UnitalCStarClass.{u}) (A : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
      ∃ (p g : A) (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
        (hpB : p ∈ B) (hp_left : ∀ b ∈ B, p * b = b) (hp_right : ∀ b ∈ B, b * p = b),
        IsStarProjection p ∧ 0 ≤ g ∧ g ≤ 1 ∧ g ∈ B ∧
        @Ω B (@cstarAlgebraOfUnitProj A _ B hB p hpB hp_left hp_right) _
          (@starOrderedRingOfUnitProj A _ _ _ B hB p hpB hp_left hp_right) ∧
        (∀ x ∈ F, ApproxMemSubalgebra ((p - g) * x) ε (B : Set A) ∧
          ApproxMemSubalgebra (x * (p - g)) ε (B : Set A)) ∧
        (∀ x ∈ F, ‖(p - g) * x - x * (p - g)‖ < ε) ∧
        CStarAlgebra.CuntzSubequiv (1 - (p - g)) a ∧
        ‖a‖ - ε ≤ ‖(p - g) * a * (p - g)‖

/-- Definitional unfolding of `InWTA`. -/
lemma inWTA_def (Ω : UnitalCStarClass.{u}) (A : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    InWTA Ω A =
      (CStarAlgebra.IsSimpleCStarAlgebra A ∧
        ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
          ∃ (p g : A) (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A))
            (hpB : p ∈ B) (hp_left : ∀ b ∈ B, p * b = b) (hp_right : ∀ b ∈ B, b * p = b),
            IsStarProjection p ∧ 0 ≤ g ∧ g ≤ 1 ∧ g ∈ B ∧
            @Ω B (@cstarAlgebraOfUnitProj A _ B hB p hpB hp_left hp_right) _
              (@starOrderedRingOfUnitProj A _ _ _ B hB p hpB hp_left hp_right) ∧
            (∀ x ∈ F, ApproxMemSubalgebra ((p - g) * x) ε (B : Set A) ∧
              ApproxMemSubalgebra (x * (p - g)) ε (B : Set A)) ∧
            (∀ x ∈ F, ‖(p - g) * x - x * (p - g)‖ < ε) ∧
            CStarAlgebra.CuntzSubequiv (1 - (p - g)) a ∧
            ‖a‖ - ε ≤ ‖(p - g) * a * (p - g)‖) := rfl

/-- **Definition 1.2**: A simple (not necessarily unital) $C^*$-algebra $A$
belongs to $\mathrm{gTA}\Omega$ if for every $\varepsilon > 0$, finite set $F \subseteq A$, and
pair of positive elements $a, y \in A_+$ with $a \ne 0$, there exist a closed $C^*$-subalgebra
$B \subseteq A$ with $B \in \Omega$ and a positive contraction $g \in B_+$ ($\|g\| \le 1$) such that
(1) $\|x g - g x\| < \varepsilon$ for $x \in F$,
(2) $g x, x g \in_\varepsilon B$ for $x \in F$,
(3) $(y^2 - y g y - \varepsilon)_+ \precsim a$, and
(4) $\|g a g\| \ge \|a\| - \varepsilon$. -/
def InGTA (Ω : NonUnitalCStarClass.{u}) (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a y : A), 0 ≤ a → a ≠ 0 → 0 ≤ y →
      ∃ (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (g : A),
        @Ω B (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ A _ _ _ _ _ B hB) _
          (@instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ B hB) ∧
        g ∈ B ∧ 0 ≤ g ∧ ‖g‖ ≤ 1 ∧
        (∀ x ∈ F, ‖x * g - g * x‖ < ε) ∧
        (∀ x ∈ F, ApproxMemSubalgebra (g * x) ε (B : Set A) ∧
          ApproxMemSubalgebra (x * g) ε (B : Set A)) ∧
        CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (y * y - y * g * y)) a ∧
        ‖a‖ - ε ≤ ‖g * a * g‖

/-- Definitional unfolding of `InGTA`. -/
lemma inGTA_def (Ω : NonUnitalCStarClass.{u}) (A : Type u) [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] :
    InGTA Ω A =
      (CStarAlgebra.IsSimpleCStarAlgebra A ∧
        ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a y : A), 0 ≤ a → a ≠ 0 → 0 ≤ y →
          ∃ (B : NonUnitalStarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (g : A),
            @Ω B (@NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ A _ _ _ _ _ B hB) _
              (@instStarOrderedRingNonUnitalStarSubalgebra A _ _ _ B hB) ∧
            g ∈ B ∧ 0 ≤ g ∧ ‖g‖ ≤ 1 ∧
            (∀ x ∈ F, ‖x * g - g * x‖ < ε) ∧
            (∀ x ∈ F, ApproxMemSubalgebra (g * x) ε (B : Set A) ∧
              ApproxMemSubalgebra (x * g) ε (B : Set A)) ∧
            CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (y * y - y * g * y)) a ∧
            ‖a‖ - ε ≤ ‖g * a * g‖) := rfl

end TracialApproximation

/-! ### Property SP, Non-Elementary Simplicity, and Stabilized Cuntz Comparison -/

section RegularityProperties

/-- **Section 2 (Property $\mathrm{SP}$)**: A $C^*$-algebra $A$ has property $\mathrm{SP}$ if
every non-zero hereditary $C^*$-subalgebra of $A$ contains a non-zero $*$-projection. -/
def HasPropertySP (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] : Prop :=
  ∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → B ≠ ⊥ →
    ∃ p ∈ B, IsStarProjection p ∧ p ≠ 0

/-- Definitional unfolding of `HasPropertySP`. -/
lemma hasPropertySP_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :
    HasPropertySP A =
      (∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → B ≠ ⊥ →
        ∃ p ∈ B, IsStarProjection p ∧ p ≠ 0) := rfl

/-- Characterization of `HasPropertySP`. -/
@[simp, grind =] lemma hasPropertySP_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] :
    HasPropertySP A ↔
      ∀ B : NonUnitalStarSubalgebra ℂ A, B.IsHereditary → B ≠ ⊥ →
        ∃ p ∈ B, IsStarProjection p ∧ p ≠ 0 := Iff.rfl

/-- A simple $C^*$-algebra $A$ is *non-elementary* (not isomorphic to $\mathcal{K}(H)$ for any
Hilbert space $H$) if it is simple and no non-zero singly generated hereditary $C^*$-subalgebra
$\overline{a A a}$ ($a \ge 0$) is one-dimensional. -/
def IsNonElementarySimple (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (a : A) (ha : 0 ≤ a), a ≠ 0 →
      ∃ b ∈ CStarAlgebra.hereditaryGen ha, ∀ c : ℂ, b ≠ c • a

/-- Definitional unfolding of `IsNonElementarySimple`. -/
lemma isNonElementarySimple_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :
    IsNonElementarySimple A =
      (CStarAlgebra.IsSimpleCStarAlgebra A ∧
        ∀ (a : A) (ha : 0 ≤ a), a ≠ 0 →
          ∃ b ∈ CStarAlgebra.hereditaryGen ha, ∀ c : ℂ, b ≠ c • a) := rfl

/-- Upper-left zero-padding of an $n \times n$ matrix into $\mathrm{M}_N(A)$ ($n \le N$). -/
noncomputable def padToMatrix {A : Type*} [Zero A] {n : ℕ} (N : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) A) : CStarMatrix (Fin N) (Fin N) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else 0

/-- Entrywise evaluation of `padToMatrix`. -/
@[simp] lemma padToMatrix_apply {A : Type*} [Zero A] {n : ℕ} (N : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) A) (i j : Fin N) :
    padToMatrix N a i j =
      if hi : i.1 < n then
        if hj : j.1 < n then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0 := rfl

/-- Orthogonal direct sum $a \oplus b \in \mathrm{M}_{n + m}(A)$ of two matrix elements. -/
noncomputable def blockDiagMatrix {A : Type*} [Zero A] {n m : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) A) (b : CStarMatrix (Fin m) (Fin m) A) :
    CStarMatrix (Fin (n + m)) (Fin (n + m)) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < n then 0 else
        b ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
          ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

/-- Entrywise evaluation of `blockDiagMatrix`. -/
lemma blockDiagMatrix_apply {A : Type*} [Zero A] {n m : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) A) (b : CStarMatrix (Fin m) (Fin m) A)
    (i j : Fin (n + m)) :
    blockDiagMatrix a b i j =
      if hi : i.1 < n then
        if hj : j.1 < n then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else
        if hj : j.1 < n then 0 else
          b ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
            ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩ := rfl

/-- $k$-fold orthogonal direct sum $k \cdot \langle a \rangle \in \mathrm{M}_{k n}(A)$. -/
noncomputable def repeatBlockMatrix {A : Type*} [Zero A] {n : ℕ} (k : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) A) : CStarMatrix (Fin (k * n)) (Fin (k * n)) A :=
  CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
      a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    else 0

/-- Entrywise evaluation of `repeatBlockMatrix`. -/
lemma repeatBlockMatrix_apply {A : Type*} [Zero A] {n : ℕ} (k : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) A) (i j : Fin (k * n)) :
    repeatBlockMatrix k a i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        a (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := rfl

/-- A positive element of the algebraic inductive limit $\mathrm{M}_\infty(A)_+$, represented by
a size $n \ge 1$ and a positive matrix $a \in \mathrm{M}_n(A)_+$. -/
structure StabilizedPos (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] where
  /-- Matrix size $n \ge 1$. -/
  size : ℕ
  /-- Positivity of the matrix dimension. -/
  size_pos : 1 ≤ size
  /-- Matrix representative in $\mathrm{M}_n(A)_+$. -/
  mat : CStarMatrix (Fin size) (Fin size) A
  /-- Positivity of the matrix representative. -/
  nonneg : 0 ≤ mat

/-- Embed a level-1 positive element $a \in A_+$ into $\mathrm{M}_\infty(A)_+$ at size $1$. -/
noncomputable def StabilizedPos.ofOne {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) : StabilizedPos A where
  size := 1
  size_pos := le_rfl
  mat := CStarMatrix.ofMatrix <| Matrix.of fun _ _ ↦ a
  nonneg := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    exact star_left_conjugate_nonneg ha (v 0)

/-- The matrix size of `StabilizedPos.ofOne` is `1`. -/
@[simp] lemma StabilizedPos.ofOne_size {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) : (StabilizedPos.ofOne ha).size = 1 := rfl

/-- Entrywise evaluation of `(StabilizedPos.ofOne ha).mat`. -/
lemma StabilizedPos.ofOne_mat_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (i j : Fin 1) :
    (StabilizedPos.ofOne ha).mat i j = a := rfl

/-- Stabilized Cuntz subequivalence $x \precsim y$ in $\mathrm{M}_\infty(A)_+$, checked in the
common matrix algebra $\mathrm{M}_{\max(n, m)}(A)$. -/
def StabCuntzSubequiv {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x y : StabilizedPos A) : Prop :=
  CStarAlgebra.CuntzSubequiv
    (padToMatrix (max x.size y.size) x.mat)
    (padToMatrix (max x.size y.size) y.mat)

/-- Stabilized Cuntz equivalence $x \sim y$ in $\mathrm{M}_\infty(A)_+$. -/
def StabCuntzEquiv {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x y : StabilizedPos A) : Prop :=
  StabCuntzSubequiv x y ∧ StabCuntzSubequiv y x

/-- **Section 2**: A positive element $a \in A_+$ is *purely positive* if it is not Cuntz
equivalent to any $*$-projection in $\mathrm{M}_\infty(A)$. -/
def IsPurelyPositive {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) : Prop :=
  0 ≤ a ∧ ∀ (n : ℕ) (p : CStarMatrix (Fin n) (Fin n) A),
    IsStarProjection p → ¬ CStarAlgebra.CuntzEquiv
      (padToMatrix (max 1 n) (CStarMatrix.ofMatrix <| Matrix.of fun (_ _ : Fin 1) ↦ a))
      (padToMatrix (max 1 n) p)

/-- **Section 2**: A $C^*$-algebra $A$ is *stably finite* if every matrix algebra
$\mathrm{M}_n(A)$ ($n \ge 1$) has finite unitization ($x y = 1 \implies y x = 1$). -/
def IsStablyFinite (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (x y : Unitization ℂ (CStarMatrix (Fin n) (Fin n) A)), x * y = 1 → y * x = 1

/-- **Definition 2.3 (`\label{def:2.3}`, Robert–Tikuisis)**: A $C^*$-algebra $A$ is
$m$-almost divisible ($m \in \mathbb{N}$) if for every $a \in \mathrm{M}_\infty(A)_+$, every
$k \in \mathbb{N}$, and every $\varepsilon > 0$, there exists $b \in \mathrm{M}_\infty(A)_+$ such
that $k \langle b \rangle \le \langle a \rangle$ and
$\langle (a - \varepsilon)_+ \rangle \le (k + 1)(m + 1) \langle b \rangle$. -/
def IsAlmostDivisible (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (m : ℕ) : Prop :=
  ∀ (a : StabilizedPos A) (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ (b : StabilizedPos A),
      let N₁ := max (k * b.size) a.size
      let N₂ := max a.size ((k + 1) * (m + 1) * b.size)
      CStarAlgebra.CuntzSubequiv (padToMatrix N₁ (repeatBlockMatrix k b.mat))
        (padToMatrix N₁ a.mat) ∧
      CStarAlgebra.CuntzSubequiv (padToMatrix N₂ (CStarAlgebra.cutDown ε a.mat))
        (padToMatrix N₂ (repeatBlockMatrix ((k + 1) * (m + 1)) b.mat))

/-- **Definition 2.4 (`\label{def:2.4}`, Elliott–Fan–Fang)**: A $C^*$-algebra $A$ is
weakly $(n, m)$-almost divisible ($n, m \in \mathbb{N}$) if for every
$a \in \mathrm{M}_\infty(A)_+$, every $k \in \mathbb{N}$, and every $\varepsilon > 0$, there exists
$b \in \mathrm{M}_\infty(A)_+$ such that $k \langle b \rangle \le n \langle a \rangle$ and
$\langle (a - \varepsilon)_+ \rangle \le (k + 1)(m + 1) \langle b \rangle$. -/
def IsWeaklyAlmostDivisible (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (n m : ℕ) : Prop :=
  ∀ (a : StabilizedPos A) (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ (b : StabilizedPos A),
      let N₁ := max (k * b.size) (n * a.size)
      let N₂ := max a.size ((k + 1) * (m + 1) * b.size)
      CStarAlgebra.CuntzSubequiv (padToMatrix N₁ (repeatBlockMatrix k b.mat))
        (padToMatrix N₁ (repeatBlockMatrix n a.mat)) ∧
      CStarAlgebra.CuntzSubequiv (padToMatrix N₂ (CStarAlgebra.cutDown ε a.mat))
        (padToMatrix N₂ (repeatBlockMatrix ((k + 1) * (m + 1)) b.mat))

/-- **Definition 2.5 (`\label{def:2.5}`, Hirshberg–Orovitz)**: A unital $C^*$-algebra $A$ is
unital tracially $\mathcal{Z}$-absorbing if $A \not\cong \mathbb{C}$ and for every finite set
$F \subseteq A$, $\varepsilon > 0$, nonzero $a \in A_+$, and $n \ge 1$, there exists an order-zero
completely positive contraction $\psi : \mathrm{M}_n(\mathbb{C}) \to A$ with
$1 - \psi(1) \precsim a$ and $\|\psi(x) y - y \psi(x)\| < \varepsilon$ for all $\|x\| = 1$ and
$y \in F$. -/
def IsUnitalTraciallyZAbsorbing (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  IsEmpty (A ≃⋆ₐ[ℂ] ℂ) ∧
    ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ (a : A), 0 ≤ a → a ≠ 0 → ∀ (n : ℕ), 1 ≤ n →
      ∃ ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A,
        ψ.IsContractive ∧ ψ.IsOrderZero ∧
        CStarAlgebra.CuntzSubequiv (1 - ψ 1) a ∧
        ∀ (x : CStarMatrix (Fin n) (Fin n) ℂ), ‖x‖ = 1 → ∀ y ∈ F,
          ‖ψ x * y - y * ψ x‖ < ε

/-- **Definition 2.6 (`\label{def:2.6}`, Amini–Golestani–Jamali–Phillips; Castillejos–Li–Szabó)**:
A simple $C^*$-algebra $A$ is tracially $\mathcal{Z}$-absorbing if $A \not\cong \mathbb{C}$ and
for every finite set $F \subseteq A$, $\varepsilon > 0$, nonzero positive elements $a, b \in A_+$,
and $n \ge 1$, there exists an order-zero completely positive contraction
$\psi : \mathrm{M}_n(\mathbb{C}) \to A$ with $(b^2 - b \psi(1) b - \varepsilon)_+ \precsim a$
and $\|\psi(x) y - y \psi(x)\| < \varepsilon$ for all $\|x\| = 1$ and $y \in F$. -/
def IsTraciallyZAbsorbing (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧ IsEmpty (A ≃⋆ₐ[ℂ] ℂ) ∧
    ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∀ (a b : A), 0 ≤ a → a ≠ 0 → 0 ≤ b → b ≠ 0 →
      ∀ (n : ℕ), 1 ≤ n →
        ∃ ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP A,
          ψ.IsContractive ∧ ψ.IsOrderZero ∧
          CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε (b * b - b * ψ 1 * b)) a ∧
          ∀ (x : CStarMatrix (Fin n) (Fin n) ℂ), ‖x‖ = 1 → ∀ y ∈ F,
            ‖ψ x * y - y * ψ x‖ < ε

/-- **Definition 2.20 (`\label{def:2.20}`, Fu–Lin)**: A unital simple $C^*$-algebra $A$ has
tracial nuclear dimension at most $n$ ($\mathrm{Tdim}_{\mathrm{nuc}} A \le n$) if for every
finite subset $\mathcal{F} \subseteq A$, $\varepsilon > 0$, and nonzero $a \in A_+$, there exist a
finite-dimensional $C^*$-algebra $F = \bigoplus_{i=0}^n F_i$, a c.p.c. map $\alpha : A \to F$, a
nonzero $n$-decomposable c.p. map $\beta : F \to A$ whose summands are contractive, and a c.p.c.
map $\gamma : A \to A$ orthogonal to $\beta(F)$ with
$\|x - \gamma(x) - \beta(\alpha(x))\| < \varepsilon$ and $\gamma(1_A) \precsim a$. -/
def HasUnitalTracialNuclearDimensionLe (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (n : ℕ) : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (ℱ : Finset A) (ε : ℝ), 0 < ε → ∀ (a : A), 0 ≤ a → a ≠ 0 →
      ∃ (m : Fin (n + 1) → ℕ) (c : ∀ i : Fin (n + 1), Fin (m i) → ℕ)
        (α : ∀ i : Fin (n + 1), A →CP CStarMatrix.MultiMatrixCStar (c i))
        (β : ∀ i : Fin (n + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A)
        (γ : A →CP A),
        (∀ x : A, ‖(fun i ↦ α i x : ∀ i, CStarMatrix.MultiMatrixCStar (c i))‖ ≤ ‖x‖) ∧
        γ.IsContractive ∧
        (∀ i : Fin (n + 1), (β i).IsContractive ∧ (β i).IsOrderZero) ∧
        (∃ i : Fin (n + 1), β i ≠ 0) ∧
        (∀ (x : A) (i : Fin (n + 1)) (y : CStarMatrix.MultiMatrixCStar (c i)),
          γ x * β i y = 0 ∧ β i y * γ x = 0) ∧
        (∀ x ∈ ℱ, ‖x - γ x - ∑ i : Fin (n + 1), β i (α i x)‖ < ε) ∧
        CStarAlgebra.CuntzSubequiv (γ 1) a

/-- **Definition 2.8 (`\label{def:2.8}`, Fu)**: A $C^*$-algebra $A$ has the second type of
tracial nuclear dimension at most $n$ ($\mathrm{T}^2\mathrm{dim}_{\mathrm{nuc}} A \le n$) if for
every finite positive subset $\mathcal{F} \subseteq A_+$, $\varepsilon > 0$, and nonzero
$a \in A_+$, there exist a finite-dimensional $C^*$-algebra $F = \bigoplus_{i=0}^n F_i$ and
completely positive maps $\psi : A \to F$ and $\varphi : F \to A$ such that:
(1) for every $x \in \mathcal{F}$, there exists $x' \in A_+$ with $x' \precsim a$ and
    $\|x - x' - \varphi(\psi(x))\| < \varepsilon$,
(2) $\|\psi\| \le 1$, and
(3) $\varphi|_{F_i}$ is a contractive completely positive order-zero map for $i = 0, \dots, n$. -/
def HasSecondTracialNuclearDimensionLe (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (n : ℕ) : Prop :=
  ∀ (ℱ : Finset A), (∀ x ∈ ℱ, 0 ≤ x) → ∀ (ε : ℝ), 0 < ε → ∀ (a : A), 0 ≤ a → a ≠ 0 →
    ∃ (m : Fin (n + 1) → ℕ) (c : ∀ i : Fin (n + 1), Fin (m i) → ℕ)
      (ψ : ∀ i : Fin (n + 1), A →CP CStarMatrix.MultiMatrixCStar (c i))
      (φ : ∀ i : Fin (n + 1), CStarMatrix.MultiMatrixCStar (c i) →CP A),
      (∀ x : A, ‖(fun i ↦ ψ i x : ∀ i, CStarMatrix.MultiMatrixCStar (c i))‖ ≤ ‖x‖) ∧
      (∀ i : Fin (n + 1), (φ i).IsContractive ∧ (φ i).IsOrderZero) ∧
      ∀ x ∈ ℱ, ∃ x' : A, 0 ≤ x' ∧ CStarAlgebra.CuntzSubequiv x' a ∧
        ‖x - x' - ∑ i : Fin (n + 1), φ i (ψ i x)‖ < ε

end RegularityProperties

end Papers.arxiv_2310_12548
