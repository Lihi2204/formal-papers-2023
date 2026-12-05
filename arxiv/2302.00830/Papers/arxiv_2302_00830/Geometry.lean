module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BlochCarleson.JonesInterpolation
public import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Strip-Cone Geometry, Inner Function Path-Connectedness, and $\mathcal{H}_{SC}$ Carriers

This module formalizes the geometric and function-theoretic foundations under standard Lean axioms
for Yue Xin and Bingzhe Hou, *"A note on connectedness of Blaschke products"*
(`arXiv:2302.00830v1`):

1. **Inner function space $\mathcal{F}$ and path-connectedness**: `InnerFunctionSpace`, its
   $H^\infty$-norm metric and topological commutative monoid structure, `coordInner`,
   `blaschkeInner`, `InSamePathComponent`, `HasInnerFactor`, and the multiplicative path-component
   stability lemma.
2. **Blaschke products with prescribed zero sequences, interpolating and one-component classes**:
   `IsBlaschkeProductWithZeros`, normalized factor phase identity $|a|/a = \bar{a}/|a|$,
   subproduct factorization along injective reindexings, `IsInterpolatingBlaschke` (with Carleson's
   equivalence to `Complex.IsUniformlySeparatedSeq` and `Complex.IsHInftyInterpolatingSeq`), and
   `IsOneComponentInner`.
3. **Strip cones $SC(\xi, \theta, T_1, T_2)$, half-plane strips $SL(\alpha, c_1, c_2)$, and the
   Cayley transform $\varphi_\xi$**: `cayleyAt`, `cayley`, `cayleyAtInv`, `stripConeArc`,
   `stripCone`, `stripLineIntercept`, `stripRegion`, circular-arc sweep characterizations in
   $\mathbb{D}$, analytic bijection onto $SL(\frac{\pi}{2} - \theta, L_1, L_2)$, and the boundary
   slope identity $\frac{\mathrm{Im}\,z}{1 - \mathrm{Re}\,z} = \frac{\mathrm{Im}\,\varphi(z)}
   {\mathrm{Re}\,\varphi(z) + 1}$.
4. **Strip-cone Blaschke classes $\mathcal{H}_{SC}$ and $\widetilde{\mathcal{H}}_{SC}$ with an
   explicit non-degenerate witness**: `IsStripConeZeroSeq`, `MemStripConeBlaschkeClass`,
   `IsFineZeroSeq`, `MemFineStripConeClass`, and the concrete infinite Blaschke product witness
   `exampleStripConeBlaschke` with zeros $z_n = 1 - 2^{-(n+1)} \in SC(1, \frac{\pi}{2}, -1, 1)$.

## Main declarations

- `Papers.arxiv_2302_00830.InnerFunctionSpace`
- `Papers.arxiv_2302_00830.InSamePathComponent`
- `Papers.arxiv_2302_00830.inSamePathComponent_mul`
- `Papers.arxiv_2302_00830.inSamePathComponent_coordInner_mul_of_left`
- `Papers.arxiv_2302_00830.IsBlaschkeProductWithZeros`
- `Papers.arxiv_2302_00830.hasInnerFactor_blaschkeInner_comp`
- `Papers.arxiv_2302_00830.IsInterpolatingBlaschke`
- `Papers.arxiv_2302_00830.isInterpolatingBlaschke_blaschkeInner_iff`
- `Papers.arxiv_2302_00830.isUniformlySeparatedSeq_iff_isHInftyInterpolatingSeq`
- `Papers.arxiv_2302_00830.stolzDomain`
- `Papers.arxiv_2302_00830.IsOneComponentInner`
- `Papers.arxiv_2302_00830.cayleyAt`, `Papers.arxiv_2302_00830.cayley`
- `Papers.arxiv_2302_00830.stripConeArc`, `Papers.arxiv_2302_00830.stripCone`
- `Papers.arxiv_2302_00830.stripLineIntercept`, `Papers.arxiv_2302_00830.stripRegion`
- `Papers.arxiv_2302_00830.bijOn_cayleyAt_stripCone`
- `Papers.arxiv_2302_00830.differentiableOn_cayleyAtInv_stripRegion`
- `Papers.arxiv_2302_00830.IsStripConeZeroSeq`,
  `Papers.arxiv_2302_00830.MemStripConeBlaschkeClass`
- `Papers.arxiv_2302_00830.IsFineZeroSeq`, `Papers.arxiv_2302_00830.MemFineStripConeClass`
- `Papers.arxiv_2302_00830.exampleFineZeroSeq`,
  `Papers.arxiv_2302_00830.exampleStripConeBlaschke`

## Source correspondence

- Section 1 (pp. 1–3): `InnerFunctionSpace`, `InSamePathComponent`, `IsBlaschkeProductWithZeros`,
  `IsInterpolatingBlaschke`, `isInterpolatingBlaschke_blaschkeInner_iff`,
  `isUniformlySeparatedSeq_iff_isHInftyInterpolatingSeq`, `stolzDomain`, `IsOneComponentInner`.
- Definition 1.1 (`\label{SC}`, p. 3): `stripConeArc`, `stripCone`, `stripCone_same`,
  `mem_stripCone_iff_arc_pos`, `mem_stripCone_iff_arc_or_chord_neg`.
- Definition 1.2 & Cayley bijection (p. 4, Figure 2): `cayleyAt`, `cayley`, `cayleyAtInv`,
  `stripLineIntercept`, `stripRegion`, `bijOn_cayleyAt_stripCone`,
  `differentiableOn_cayleyAt_stripCone`, `differentiableOn_cayleyAtInv_stripRegion`.
- Definition 1.3 (p. 4): `IsStripConeZeroSeq`, `MemStripConeBlaschkeClass`.
- Lemma 2.1 (`\label{factorconnect}`, p. 5): `inSamePathComponent_mul`,
  `inSamePathComponent_coordInner_mul_of_left`,
  `inSamePathComponent_coordInner_mul_of_hasInnerFactor`.
- Definition 2.6 (`\label{fine}`, p. 9): `IsFineZeroSeq`, `MemFineStripConeClass`.

## Formalization Notes

- In Definition 2.6(2) (`\label{fine}`, line 549 of `arXiv:2302.00830v1`), the text writes
  "$|\xi - z_n|$ non-increasingly tends to $\xi$, as $n \to \infty$" (a typographical slip where the
  nonnegative real modulus $|\xi - z_n|$ is written as tending to $\xi \in \partial\mathbb{D}$
  instead of $0$, whereas Definition 1.3(ii) on line 180 correctly writes "$|\xi - z_n|$
  non-increasingly tends to $0$"). `IsFineZeroSeq` formalizes the intended limit
  $|\xi - z_n| \to 0$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter Topology
open scoped ComplexConjugate

/-! ### 1. Inner function space $\mathcal{F}$ and path-connectedness -/

/-- The space $\mathcal{F}$ of all inner functions on the open unit disk $B(0, 1) \subset
\mathbb{C}$, equipped with the uniform metric topology induced by $H^\infty(B(0, 1))$. -/
def InnerFunctionSpace : Type :=
  {f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) // Complex.IsInnerElement f}

/-- Explicit subtype formula for `InnerFunctionSpace`. -/
theorem innerFunctionSpace_def :
    InnerFunctionSpace =
      {f : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) // Complex.IsInnerElement f} := rfl

/-- Uniform $H^\infty$-norm metric on `InnerFunctionSpace`. -/
noncomputable instance instMetricSpaceInnerFunctionSpace : MetricSpace InnerFunctionSpace :=
  Subtype.metricSpace

/-- Coercion from `InnerFunctionSpace` to the ambient algebra $H^\infty(B(0, 1))$. -/
instance instCoeOutInnerFunctionSpace :
    CoeOut InnerFunctionSpace (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) := ⟨Subtype.val⟩

/-- Extensionality for elements of `InnerFunctionSpace` via their underlying $H^\infty$ elements. -/
@[ext] theorem InnerFunctionSpace.ext {f g : InnerFunctionSpace} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Uniform metric distance on `InnerFunctionSpace` equals $\|f - g\|_\infty$. -/
theorem dist_innerFunctionSpace_eq (f g : InnerFunctionSpace) : dist f g = ‖f.1 - g.1‖ :=
  dist_eq_norm f.1 g.1

/-- Multiplicative identity `1` in `InnerFunctionSpace`. -/
noncomputable instance instOneInnerFunctionSpace : One InnerFunctionSpace :=
  ⟨⟨1, Complex.isInnerElement_one⟩⟩

/-- Pointwise multiplication of inner functions in `InnerFunctionSpace`. -/
noncomputable instance instMulInnerFunctionSpace : Mul InnerFunctionSpace :=
  ⟨fun f g ↦ ⟨f.1 * g.1, f.2.mul g.2⟩⟩

/-- Underlying $H^\infty$ element of `1 : InnerFunctionSpace`. -/
@[simp, grind =] theorem coe_one_innerFunctionSpace :
    ((1 : InnerFunctionSpace) : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = 1 := rfl

/-- Underlying $H^\infty$ element of a product in `InnerFunctionSpace`. -/
@[simp, grind =] theorem coe_mul_innerFunctionSpace (f g : InnerFunctionSpace) :
    ((f * g : InnerFunctionSpace) : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1 * g.1 := rfl

/-- Commutative monoid structure on `InnerFunctionSpace` under multiplication. -/
noncomputable instance instCommMonoidInnerFunctionSpace : CommMonoid InnerFunctionSpace where
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)

/-- Underlying $H^\infty$ element of a natural power in `InnerFunctionSpace`. -/
@[simp, grind =] theorem coe_pow_innerFunctionSpace (f : InnerFunctionSpace) (n : ℕ) :
    ((f ^ n : InnerFunctionSpace) : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = f.1 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, coe_mul_innerFunctionSpace, ih]

/-- Joint continuity of multiplication on `InnerFunctionSpace` in the $H^\infty$-norm topology. -/
instance instContinuousMulInnerFunctionSpace : ContinuousMul InnerFunctionSpace where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))
    (fun p ↦ p.1.2.mul p.2.2)

/-- The coordinate inner function $z \mapsto z$ in $\mathcal{F}$. -/
noncomputable def coordInner : InnerFunctionSpace :=
  ⟨Complex.hInftyCoord, Complex.isInnerElement_hInftyCoord⟩

/-- Explicit definition of `coordInner`. -/
theorem coordInner_def :
    coordInner = ⟨Complex.hInftyCoord, Complex.isInnerElement_hInftyCoord⟩ := rfl

/-- Underlying $H^\infty$ element of `coordInner`. -/
@[simp, grind =] theorem coe_coordInner :
    (coordInner : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) = Complex.hInftyCoord := rfl

/-- Unimodular constant inner function $\lambda \in S^1$ viewed in $\mathcal{F}$. -/
noncomputable def constInner (u : Circle) : InnerFunctionSpace :=
  ⟨algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ),
    Complex.isInnerElement_algebraMap (Circle.norm_coe u)⟩

/-- Explicit definition of `constInner`. -/
theorem constInner_def (u : Circle) :
    constInner u = ⟨algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ),
      Complex.isInnerElement_algebraMap (Circle.norm_coe u)⟩ := rfl

/-- Underlying $H^\infty$ element of `constInner`. -/
@[simp, grind =] theorem coe_constInner (u : Circle) :
    (constInner u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) =
      algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := rfl

/-- Bundled Blaschke product in $\mathcal{F}$ associated to a unimodular constant $u \in S^1$ and a
countable Blaschke sequence $z : \iota \to \mathbb{C}$. -/
noncomputable def blaschkeInner {ι : Type*} [Countable ι] (u : Circle) {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) : InnerFunctionSpace :=
  ⟨Complex.blaschkeSeqHInfty u hz,
    (Complex.isBlaschkeElement_blaschkeSeqHInfty u hz).isInnerElement⟩

/-- Explicit definition of `blaschkeInner`. -/
theorem blaschkeInner_def {ι : Type*} [Countable ι] (u : Circle) {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) :
    blaschkeInner u hz = ⟨Complex.blaschkeSeqHInfty u hz,
      (Complex.isBlaschkeElement_blaschkeSeqHInfty u hz).isInnerElement⟩ := rfl

/-- Underlying $H^\infty$ element of `blaschkeInner`. -/
@[simp, grind =] theorem coe_blaschkeInner {ι : Type*} [Countable ι] (u : Circle) {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) :
    (blaschkeInner u hz : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) =
      Complex.blaschkeSeqHInfty u hz := rfl

/-- Path-connectedness equivalence relation $f \sim g$ in the inner function space $\mathcal{F}$
under the uniform $H^\infty$-norm topology. -/
def InSamePathComponent (f g : InnerFunctionSpace) : Prop := Joined f g

/-- Explicit propositional formula for `InSamePathComponent`. -/
theorem inSamePathComponent_def (f g : InnerFunctionSpace) :
    InSamePathComponent f g = Joined f g := rfl

/-- Definitional characterization of `InSamePathComponent` via `Joined`. -/
@[simp, grind =] theorem inSamePathComponent_iff {f g : InnerFunctionSpace} :
    InSamePathComponent f g ↔ Joined f g := Iff.rfl

/-- Reflexivity of $f \sim g$ on $\mathcal{F}$. -/
@[refl] theorem InSamePathComponent.refl (f : InnerFunctionSpace) : InSamePathComponent f f :=
  Joined.refl f

/-- Symmetry of $f \sim g$ on $\mathcal{F}$. -/
@[symm] theorem InSamePathComponent.symm {f g : InnerFunctionSpace} (h : InSamePathComponent f g) :
    InSamePathComponent g f := Joined.symm h

/-- Transitivity of $f \sim g$ on $\mathcal{F}$. -/
@[trans] theorem InSamePathComponent.trans {f g k : InnerFunctionSpace}
    (hfg : InSamePathComponent f g) (hgk : InSamePathComponent g k) :
    InSamePathComponent f k := Joined.trans hfg hgk

/-- Multiplicative compatibility of path-components in $\mathcal{F}$: if $\varphi_1 \sim \psi_1$
and $\varphi_2 \sim \psi_2$, then $\varphi_1 \cdot \varphi_2 \sim \psi_1 \cdot \psi_2$. -/
theorem InSamePathComponent.mul {φ₁ φ₂ ψ₁ ψ₂ : InnerFunctionSpace}
    (h₁ : InSamePathComponent φ₁ ψ₁) (h₂ : InSamePathComponent φ₂ ψ₂) :
    InSamePathComponent (φ₁ * φ₂) (ψ₁ * ψ₂) := by
  rcases h₁ with ⟨γ₁⟩; rcases h₂ with ⟨γ₂⟩
  exact ⟨⟨⟨fun t ↦ γ₁ t * γ₂ t, γ₁.continuous.mul γ₂.continuous⟩, by simp, by simp⟩⟩

/-- Multiplicative stability of path-connectedness in $\mathcal{F}$: for $f = \varphi_1 \cdot
\varphi_2$ and $g = \psi_1 \cdot \psi_2$ in $\mathcal{F}$, $\varphi_1 \sim \psi_1$ and
$\varphi_2 \sim \psi_2$ imply $f \sim g$. -/
theorem inSamePathComponent_mul {f g φ₁ φ₂ ψ₁ ψ₂ : InnerFunctionSpace}
    (hf : f = φ₁ * φ₂) (hg : g = ψ₁ * ψ₂)
    (h₁ : InSamePathComponent φ₁ ψ₁) (h₂ : InSamePathComponent φ₂ ψ₂) :
    InSamePathComponent f g := by subst hf hg; exact h₁.mul h₂

/-- Shift-connectedness propagation along inner factorizations: if $f = \varphi_1 \cdot \varphi_2$
and $\varphi_1 \sim z \varphi_1$, then $f \sim z f$. -/
theorem inSamePathComponent_coordInner_mul_of_left {f φ₁ φ₂ : InnerFunctionSpace}
    (hf : f = φ₁ * φ₂) (h₁ : InSamePathComponent φ₁ (coordInner * φ₁)) :
    InSamePathComponent f (coordInner * f) := by
  subst hf; rw [← mul_assoc]; exact h₁.mul (.refl φ₂)

/-- Inner divisibility relation: `HasInnerFactor B₁ B` holds when $B = B_1 \cdot Q$ for some inner
function $Q \in \mathcal{F}$. -/
def HasInnerFactor (B₁ B : InnerFunctionSpace) : Prop := ∃ Q : InnerFunctionSpace, B = B₁ * Q

/-- Explicit propositional formula for `HasInnerFactor`. -/
theorem hasInnerFactor_def (B₁ B : InnerFunctionSpace) :
    HasInnerFactor B₁ B = ∃ Q : InnerFunctionSpace, B = B₁ * Q := rfl

/-- Definitional characterization of `HasInnerFactor`. -/
@[simp, grind =] theorem hasInnerFactor_iff {B₁ B : InnerFunctionSpace} :
    HasInnerFactor B₁ B ↔ ∃ Q : InnerFunctionSpace, B = B₁ * Q := Iff.rfl

/-- Reflexivity of `HasInnerFactor`. -/
@[refl] theorem HasInnerFactor.refl (B : InnerFunctionSpace) : HasInnerFactor B B :=
  ⟨1, (mul_one B).symm⟩

/-- Transitivity of `HasInnerFactor`. -/
@[trans] theorem HasInnerFactor.trans {B₁ B₂ B₃ : InnerFunctionSpace}
    (h₁₂ : HasInnerFactor B₁ B₂) (h₂₃ : HasInnerFactor B₂ B₃) : HasInnerFactor B₁ B₃ := by
  rcases h₁₂ with ⟨Q₁, rfl⟩; rcases h₂₃ with ⟨Q₂, rfl⟩; exact ⟨Q₁ * Q₂, mul_assoc B₁ Q₁ Q₂⟩

/-- If an inner factor $B_1$ of $B$ satisfies $B_1 \sim z B_1$, then $B \sim z B$. -/
theorem inSamePathComponent_coordInner_mul_of_hasInnerFactor {B₁ B : InnerFunctionSpace}
    (hfac : HasInnerFactor B₁ B) (hconn : InSamePathComponent B₁ (coordInner * B₁)) :
    InSamePathComponent B (coordInner * B) :=
  let ⟨_, hB⟩ := hfac; inSamePathComponent_coordInner_mul_of_left hB hconn

/-! ### 2. Blaschke products with zero sequences, interpolating and one-component classes -/

/-- Phase normalization identity $\frac{|a|}{a} = \frac{\bar{a}}{|a|}$ for every nonzero complex
number $a \ne 0$, reconciling $\frac{|z_n|}{z_n}\frac{z_n - z}{1 - \overline{z_n} z}$ with
`Complex.normalizedBlaschkeFactor`. -/
theorem div_norm_eq_conj_div_norm {a : ℂ} (ha : a ≠ 0) :
    (‖a‖ : ℂ) / a = starRingEnd ℂ a / (‖a‖ : ℂ) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  rw [div_eq_div_iff ha hn, ← sq, Complex.conj_mul']

/-- For $a \ne 0$, `Complex.normalizedBlaschkeFactor a z` equals
$\frac{|a|}{a} \frac{a - z}{1 - \bar{a} z}$. -/
theorem normalizedBlaschkeFactor_eq_div_norm {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    Complex.normalizedBlaschkeFactor a z =
      ((‖a‖ : ℂ) / a) * ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  rw [Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha,
    div_norm_eq_conj_div_norm ha]

/-- `IsBlaschkeProductWithZeros B z` states that the inner function $B \in \mathcal{F}$ is a
Blaschke product of the form $B(w) = \lambda w^m \prod_{n=0}^\infty \frac{|z_n|}{z_n}
\frac{z_n - w}{1 - \overline{z_n} w}$ for some unimodular $\lambda \in S^1$, multiplicity $m \in
\mathbb{N}$, and Blaschke sequence $z : \mathbb{N} \to B(0, 1) \setminus \{0\}$. -/
def IsBlaschkeProductWithZeros (B : InnerFunctionSpace) (z : ℕ → ℂ) : Prop :=
  ∃ (u : Circle) (m : ℕ) (hz : Complex.IsBlaschkeSeq z),
    (∀ n, z n ≠ 0) ∧ B.1 = Complex.hInftyCoord ^ m * Complex.blaschkeSeqHInfty u hz

/-- Explicit propositional formula for `IsBlaschkeProductWithZeros`. -/
theorem isBlaschkeProductWithZeros_def (B : InnerFunctionSpace) (z : ℕ → ℂ) :
    IsBlaschkeProductWithZeros B z = ∃ (u : Circle) (m : ℕ) (hz : Complex.IsBlaschkeSeq z),
      (∀ n, z n ≠ 0) ∧ B.1 = Complex.hInftyCoord ^ m * Complex.blaschkeSeqHInfty u hz := rfl

/-- Definitional characterization of `IsBlaschkeProductWithZeros`. -/
@[simp, grind =] theorem isBlaschkeProductWithZeros_iff {B : InnerFunctionSpace} {z : ℕ → ℂ} :
    IsBlaschkeProductWithZeros B z ↔ ∃ (u : Circle) (m : ℕ) (hz : Complex.IsBlaschkeSeq z),
      (∀ n, z n ≠ 0) ∧ B.1 = Complex.hInftyCoord ^ m * Complex.blaschkeSeqHInfty u hz := Iff.rfl

/-- Every bundled Blaschke product `blaschkeInner u hz` with nonvanishing sequence $z_n \ne 0$
satisfies `IsBlaschkeProductWithZeros` with $m = 0$. -/
theorem isBlaschkeProductWithZeros_blaschkeInner (u : Circle) {z : ℕ → ℂ}
    (hz : Complex.IsBlaschkeSeq z) (hne : ∀ n, z n ≠ 0) :
    IsBlaschkeProductWithZeros (blaschkeInner u hz) z :=
  ⟨u, 0, hz, hne, by simp⟩

/-- Precomposing a Blaschke sequence along an injective reindexing preserves `IsBlaschkeSeq`. -/
theorem isBlaschkeSeq_comp_injective {ι κ : Type*} {z : ι → ℂ} (hz : Complex.IsBlaschkeSeq z)
    {φ : κ → ι} (hφ : Function.Injective φ) : Complex.IsBlaschkeSeq (z ∘ φ) :=
  ⟨fun k ↦ hz.1 (φ k), hz.2.comp_injective hφ⟩

/-- Proof irrelevance of `Complex.blaschkeSeqHInfty` in the `IsBlaschkeSeq` witness. -/
private lemma blaschkeSeqHInfty_congr {ι : Type*} (u : Circle) {z₁ z₂ : ι → ℂ}
    (h : z₁ = z₂) (hz₁ : Complex.IsBlaschkeSeq z₁) (hz₂ : Complex.IsBlaschkeSeq z₂) :
    Complex.blaschkeSeqHInfty u hz₁ = Complex.blaschkeSeqHInfty u hz₂ := by
  subst h; apply Subtype.ext; ext w; rfl

/-- Extracting a normalized Blaschke subproduct along an injective reindexing $\varphi :
\mathbb{N} \to \mathbb{N}$ produces an inner factor of $B$ whose zero sequence is $z \circ
\varphi$. -/
theorem hasInnerFactor_blaschkeInner_comp {B : InnerFunctionSpace} {z : ℕ → ℂ}
    (hB : IsBlaschkeProductWithZeros B z) {φ : ℕ → ℕ} (hφ : Function.Injective φ) :
    ∃ (B₁ : InnerFunctionSpace) (hz₁ : Complex.IsBlaschkeSeq (z ∘ φ)),
      B₁ = blaschkeInner 1 hz₁ ∧
      IsBlaschkeProductWithZeros B₁ (z ∘ φ) ∧
      HasInnerFactor B₁ B := by
  rcases hB with ⟨u, m, hz, hne, hBeq⟩
  let hz₁ : Complex.IsBlaschkeSeq (z ∘ φ) := isBlaschkeSeq_comp_injective hz hφ
  let B₁ : InnerFunctionSpace := blaschkeInner 1 hz₁
  refine ⟨B₁, hz₁, rfl, isBlaschkeProductWithZeros_blaschkeInner 1 hz₁ (fun k ↦ hne (φ k)), ?_⟩
  let S : Set ℕ := Set.range φ
  let e : ℕ ≃ S := Equiv.ofInjective φ hφ
  have hsub_eq : Complex.blaschkeSeqHInfty 1 hz₁ = Complex.blaschkeSubProd 1 hz S := by
    rw [Complex.blaschkeSubProd_def,
      ← Complex.blaschkeSeqHInfty_comp_equiv 1 (hz.subtype S) e]
    exact blaschkeSeqHInfty_congr 1 rfl hz₁ ((hz.subtype S).comp_equiv e)
  have hu_split : Complex.blaschkeSubProd u hz S =
      Complex.blaschkeSubProd 1 hz S *
        (algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) := by
    apply Subtype.ext; ext w
    change Complex.blaschkeSeqMap u (fun j : S ↦ z j.1) w.1 =
      Complex.blaschkeSeqMap 1 (fun j : S ↦ z j.1) w.1 * (u : ℂ)
    simp [Complex.blaschkeSeqMap_def, mul_comm]
  let remInner : InnerFunctionSpace :=
    ⟨Complex.blaschkeSubProd 1 hz Sᶜ,
      (Complex.isBlaschkeElement_blaschkeSubProd 1 hz Sᶜ).isInnerElement⟩
  let Q : InnerFunctionSpace := coordInner ^ m * constInner u * remInner
  refine ⟨Q, ?_⟩
  apply InnerFunctionSpace.ext
  rw [coe_mul_innerFunctionSpace, hBeq, Complex.blaschkeSubProd_compl u hz S, hu_split]
  have hB₁_coe : B₁.1 = Complex.blaschkeSubProd 1 hz S := hsub_eq
  have hQ_coe : Q.1 = Complex.hInftyCoord ^ m *
      (algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) *
      Complex.blaschkeSubProd 1 hz Sᶜ := by
    dsimp only [Q]
    rw [coe_mul_innerFunctionSpace, coe_mul_innerFunctionSpace, coe_pow_innerFunctionSpace,
      coe_coordInner, coe_constInner]
  rw [hB₁_coe, hQ_coe]
  ring

/-- An inner function $B \in \mathcal{F}$ is an *interpolating Blaschke product* if its underlying
$H^\infty$ element satisfies `Complex.IsInterpolatingBlaschkeElement`. -/
def IsInterpolatingBlaschke (B : InnerFunctionSpace) : Prop :=
  Complex.IsInterpolatingBlaschkeElement B.1

/-- Explicit propositional formula for `IsInterpolatingBlaschke`. -/
theorem isInterpolatingBlaschke_def (B : InnerFunctionSpace) :
    IsInterpolatingBlaschke B = Complex.IsInterpolatingBlaschkeElement B.1 := rfl

/-- Definitional characterization of `IsInterpolatingBlaschke`. -/
@[simp, grind =]
theorem isInterpolatingBlaschke_iff {B : InnerFunctionSpace} :
    IsInterpolatingBlaschke B ↔ Complex.IsInterpolatingBlaschkeElement B.1 := Iff.rfl

/-- Carleson's characterization of interpolating Blaschke products on $\mathbb{N}$-indexed Blaschke
sequences: `blaschkeInner u hz` is an interpolating Blaschke product if and only if $z$ is
uniformly separated (`Complex.IsUniformlySeparatedSeq z`). -/
theorem isInterpolatingBlaschke_blaschkeInner_iff (u : Circle) {z : ℕ → ℂ}
    (hz : Complex.IsBlaschkeSeq z) :
    IsInterpolatingBlaschke (blaschkeInner u hz) ↔ Complex.IsUniformlySeparatedSeq z := by
  constructor
  · intro hB
    rw [isInterpolatingBlaschke_iff, coe_blaschkeInner] at hB
    have hzero : ∃ w : ball (0 : ℂ) 1, (Complex.blaschkeSeqHInfty u hz).1 w = 0 :=
      ⟨⟨z 0, hz.1 0⟩, (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz ⟨z 0, hz.1 0⟩).mpr ⟨0, rfl⟩⟩
    obtain ⟨η, c, hη, hc, hderiv⟩ :=
      Complex.exists_deriv_lower_bound_of_isInterpolatingBlaschkeElement hB hzero
    refine ⟨hz.1, c, hc, fun k ↦ ?_⟩
    have hm : Multipliable (fun j : ({k}ᶜ : Set ℕ) ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) :=
      Complex.multipliable_pseudoHyperbolicExpr (hz.subtype ({k}ᶜ : Set ℕ)) (hz.1 k)
    have hcomm : (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) =
        (fun j : ({k}ᶜ : Set ℕ) ↦ TauCeti.pseudoHyperbolicExpr (z k) (z j.1)) := by
      ext j; exact TauCeti.pseudoHyperbolicExpr_comm _ _
    refine ⟨hcomm ▸ hm, ?_⟩
    let wk : ball (0 : ℂ) 1 := ⟨z k, hz.1 k⟩
    have hwk0 : (Complex.blaschkeSeqHInfty u hz).1 wk = 0 :=
      (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz wk).mpr ⟨k, rfl⟩
    have hlb := hderiv wk (by rw [hwk0, norm_zero]; exact hη)
    let bk := Complex.blaschkeSubProd u hz ({k}ᶜ : Set ℕ)
    let α : ℂ → ℂ := Complex.normalizedBlaschkeFactor (z k)
    let g : ℂ → ℂ := Complex.bcfZeroExtend bk.1
    have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
    have hev : Complex.bcfZeroExtend (Complex.blaschkeSeqHInfty u hz).1 =ᶠ[𝓝 (z k)]
        fun ζ ↦ α ζ * g ζ := by
      filter_upwards [isOpen_ball.mem_nhds (hz.1 k)] with ζ hζ
      dsimp only [g]
      rw [Complex.bcfZeroExtend_of_mem _ hζ, Complex.bcfZeroExtend_of_mem bk.1 hζ]
      have hsplit := Complex.blaschkeSubProd_singleton_mul_sdiff u hz
        (S := Set.univ) (Set.mem_univ k) ⟨ζ, hζ⟩
      rw [Complex.blaschkeSubProd_univ] at hsplit
      have hcompl : (Set.univ \ {k} : Set ℕ) = {k}ᶜ := by ext j; simp
      rwa [hcompl] at hsplit
    have hα_d : DifferentiableAt ℂ α (z k) := by
      by_cases hk0 : z k = 0
      · rw [show α = id from funext fun ζ ↦ by simp [α, hk0]]
        exact differentiableAt_id
      · rw [show α = fun ζ ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
            ((z k - ζ) / (1 - starRingEnd ℂ (z k) * ζ)) from
            funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        exact (differentiableAt_const _).mul
          (((differentiableAt_const _).sub differentiableAt_id).div
            ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id))
            (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz.1 k) (hz.1 k)))
    have hg_d : DifferentiableAt ℂ g (z k) :=
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend bk).1.differentiableAt
        (isOpen_ball.mem_nhds (hz.1 k))
    have hα0 : α (z k) = 0 := by
      dsimp only [α]; rw [Complex.normalizedBlaschkeFactor_def]; split_ifs with hk0 <;> simp [hk0]
    have hd_eq : deriv (Complex.bcfZeroExtend (Complex.blaschkeSeqHInfty u hz).1) (z k) =
        deriv α (z k) * g (z k) := by
      have hmul_d : HasDerivAt (fun ζ ↦ α ζ * g ζ)
          (deriv α (z k) * g (z k) + α (z k) * deriv g (z k)) (z k) :=
        hα_d.hasDerivAt.mul hg_d.hasDerivAt
      rw [hev.deriv_eq, hmul_d.deriv, hα0, zero_mul, add_zero]
    have hdα_le : (1 - ‖z k‖ ^ 2) * ‖deriv α (z k)‖ ≤ 1 := by
      by_cases hk0 : z k = 0
      · have hfun : α = id := funext fun ζ ↦ by simp [α, hk0]
        rw [hfun, deriv_id, hk0, norm_zero, zero_pow two_ne_zero, sub_zero, norm_one, mul_one]
      · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hzk.le hzk
        have hapos : 0 < ‖z k‖ := norm_pos_iff.mpr hk0
        have hunit : ‖starRingEnd ℂ (z k) / (‖z k‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
        have hfun : α = fun ζ ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
            ((z k - ζ) / (1 - starRingEnd ℂ (z k) * ζ)) :=
          funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk0
        have hd_num : HasDerivAt (fun ζ : ℂ ↦ z k - ζ) (-1) (z k) :=
          (hasDerivAt_id (z k)).const_sub (z k)
        have hd_den : HasDerivAt (fun ζ : ℂ ↦ 1 - starRingEnd ℂ (z k) * ζ)
            (-(starRingEnd ℂ (z k))) (z k) := by
          have hid : HasDerivAt (fun ζ : ℂ ↦ starRingEnd ℂ (z k) * ζ)
              (starRingEnd ℂ (z k) * 1) (z k) :=
            (hasDerivAt_id' (z k)).const_mul (starRingEnd ℂ (z k))
          simpa only [mul_one] using hid.const_sub (1 : ℂ)
        have hd_all : HasDerivAt
            (fun ζ : ℂ ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
              ((z k - ζ) / (1 - starRingEnd ℂ (z k) * ζ)))
            ((starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
              (((-1) * (1 - starRingEnd ℂ (z k) * z k) - (z k - z k) * (-(starRingEnd ℂ (z k)))) /
                (1 - starRingEnd ℂ (z k) * z k) ^ 2)) (z k) :=
          (hd_num.div hd_den hden).const_mul (starRingEnd ℂ (z k) / (‖z k‖ : ℂ))
        have hden_eq : 1 - starRingEnd ℂ (z k) * z k = ((1 - ‖z k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']; push_cast; ring
        have hpos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzk
        rw [hfun, hd_all.deriv, sub_self, zero_mul, sub_zero, neg_one_mul, hden_eq, norm_mul,
          hunit, one_mul, norm_div, norm_neg, norm_pow, Complex.norm_of_nonneg hpos.le,
          pow_two (1 - ‖z k‖ ^ 2), div_mul_cancel_left₀ hpos.ne', mul_inv_cancel₀ hpos.ne']
    have hgzk : ‖g (z k)‖ = ∏' j : {j : ℕ // j ≠ k},
        TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := by
      dsimp only [g]
      rw [Complex.bcfZeroExtend_of_mem bk.1 (hz.1 k), Complex.norm_blaschkeSubProd_apply]
      exact tprod_congr fun j ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [← hgzk]
    rw [show wk.1 = z k from rfl, hd_eq, norm_mul, ← mul_assoc] at hlb
    exact hlb.trans (mul_le_of_le_one_left (norm_nonneg _) hdα_le)
  · intro hsep
    rw [isInterpolatingBlaschke_iff, coe_blaschkeInner,
      blaschkeSeqHInfty_congr u rfl hz hsep.isBlaschkeSeq]
    exact Complex.isInterpolatingBlaschkeElement_blaschkeSeqHInfty u hsep

private lemma multipliable_and_le_tprod_of_finset_ge {α : Type*} {f : α → ℝ} {δ : ℝ}
    (hf1 : ∀ a, f a ≤ 1) (hδ : 0 < δ) (hprod : ∀ s : Finset α, δ ≤ ∏ a ∈ s, f a) :
    Multipliable f ∧ δ ≤ ∏' a, f a := by
  have hf_pos : ∀ a : α, 0 < f a := fun a ↦ hδ.trans_le (by simpa using hprod {a})
  have hu : Summable (fun a : α ↦ -Real.log (f a)) := by
    refine summable_of_sum_le
      (fun a ↦ neg_nonneg.mpr (Real.log_nonpos (hf_pos a).le (hf1 a)))
      (c := -Real.log δ) fun s ↦ ?_
    have hexp : δ ≤ Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
      calc δ ≤ ∏ a ∈ s, f a := hprod s
        _ = ∏ a ∈ s, Real.exp (Real.log (f a)) :=
            Finset.prod_congr rfl fun a _ ↦ (Real.exp_log (hf_pos a)).symm
        _ = Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
            rw [← Finset.sum_neg_distrib, ← Real.exp_sum]
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ (neg_neg _).symm
    have hlog := Real.log_le_log hδ hexp
    rw [Real.log_exp] at hlog; linarith
  have hhp : HasProd f (Real.exp (-∑' a : α, -Real.log (f a))) :=
    hu.hasSum.neg.rexp.congr fun s ↦ Finset.prod_congr rfl fun a _ ↦ by
      dsimp [Function.comp]; rw [neg_neg, Real.exp_log (hf_pos a)]
  exact ⟨hhp.multipliable, ge_of_tendsto hhp.multipliable.hasProd (Eventually.of_forall hprod)⟩

private lemma exists_holo_quotient_moebius {f : ℂ → ℂ} {M : ℝ} {a : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M)
    (ha : a ∈ ball (0 : ℂ) 1) (hfa : f a = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ ≤ M) ∧
      (∀ w ∈ ball (0 : ℂ) 1, f w = ((w - a) / (1 - starRingEnd ℂ a * w)) * q w) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hneg_lt : ‖-a‖ < 1 := by simpa using ha_lt
  let ψ : ℂ → ℂ := fun ξ ↦ (ξ - (-a)) / (1 - starRingEnd ℂ (-a) * ξ)
  let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  let g : ℂ → ℂ := f ∘ ψ
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.comp hψ_diff hψ_maps
  have hg0 : g 0 = 0 := by simp [g, ψ, hfa]
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) M) := fun ξ hξ ↦ by
    rw [hg0, mem_closedBall_zero_iff]; exact hM (ψ ξ) (hψ_maps hξ)
  have hd_diff : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff
  refine ⟨dslope g 0 ∘ φ, hd_diff.comp hφ_diff hφ_maps, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simpa only [Function.comp_apply, div_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hg_diff hg_maps (hφ_maps hw)
  · have hslope := sub_smul_dslope g 0 (φ w)
    rw [sub_zero, smul_eq_mul, hg0, sub_zero] at hslope
    have hinv : ψ (φ w) = w :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hw
    dsimp only [Function.comp_apply]; rw [hslope]; dsimp only [g, Function.comp_apply]; rw [hinv]

private lemma norm_le_mul_finset_prod_ph {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    {n : ℕ} (s : Finset {j : ℕ // j ≠ n}) {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M)
    (hzero : ∀ j ∈ s, f (z j.1) = 0) :
    ‖f (z n)‖ ≤ M * ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.1) (z n) := by
  suffices hfac : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ ≤ M) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        f w = (∏ j ∈ s, (w - z j.1) / (1 - starRingEnd ℂ (z j.1) * w)) * q w) by
    obtain ⟨q, -, hq_le, hq_eq⟩ := hfac
    rw [hq_eq (z n) (hz n), norm_mul, Complex.norm_prod]
    have hprod_eq : (∏ j ∈ s, ‖(z n - z j.1) / (1 - starRingEnd ℂ (z j.1) * z n)‖) =
        ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.1) (z n) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [← TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_comm]
    rw [hprod_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq_le (z n) (hz n))
      (Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, hbound, fun w _ ↦ by simp⟩
  | @insert j₀ s hj₀ ih =>
    obtain ⟨q₀, hq₀_diff, hq₀_le, hq₀_eq⟩ :=
      ih (fun j hj ↦ hzero j (Finset.mem_insert_of_mem hj))
    have hq₀_zero : q₀ (z j₀.1) = 0 := by
      have hf0 : f (z j₀.1) = 0 := hzero j₀ (Finset.mem_insert_self j₀ s)
      rw [hq₀_eq (z j₀.1) (hz j₀.1)] at hf0
      have hp_ne : (∏ j ∈ s, (z j₀.1 - z j.1) / (1 - starRingEnd ℂ (z j.1) * z j₀.1)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ div_ne_zero ?_ ?_
        · exact sub_ne_zero.mpr fun heq ↦ hj₀ (Subtype.ext (hinj heq) ▸ hj)
        · exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz j₀.1) (hz j.1)
      exact (mul_eq_zero.mp hf0).resolve_left hp_ne
    obtain ⟨q₁, hq₁_diff, hq₁_le, hq₁_eq⟩ :=
      exists_holo_quotient_moebius hq₀_diff hq₀_le (hz j₀.1) hq₀_zero
    refine ⟨q₁, hq₁_diff, hq₁_le, fun w hw ↦ ?_⟩
    rw [hq₀_eq w hw, hq₁_eq w hw, Finset.prod_insert hj₀]; ring

/-- Carleson's interpolation theorem for sequences in $B(0, 1)$: a sequence $z : \mathbb{N} \to
\mathbb{C}$ is uniformly Blaschke separated (`Complex.IsUniformlySeparatedSeq z`) if and only if it
is an $H^\infty(\mathbb{D})$-interpolating sequence (`Complex.IsHInftyInterpolatingSeq z`). -/
theorem isUniformlySeparatedSeq_iff_isHInftyInterpolatingSeq {z : ℕ → ℂ} :
    Complex.IsUniformlySeparatedSeq z ↔ Complex.IsHInftyInterpolatingSeq z := by
  constructor
  · intro hsep
    obtain ⟨hzb, δ, hδ, hprod⟩ := Complex.isUniformlySeparatedSeq_iff.mp hsep
    let δ₀ : ℝ := min δ 1
    have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
    have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
    have hlog_nn : 0 ≤ Real.log (1 / δ₀) := Real.log_nonneg (one_le_div hδ₀_pos |>.mpr hδ₀_le)
    have hcarl : Complex.IsCarlesonSeq z := by
      refine ⟨2 * (8 + 232 * Real.log (1 / δ₀)),
        Complex.isCarlesonSeqWith_iff_summable_tsum_le.mpr ⟨by positivity, hzb, fun w hw ↦ ?_⟩⟩
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      let ζ : ℕ → ℂ := fun k ↦ (z k - w) / (1 - starRingEnd ℂ w * z k)
      have hζ_ball : ∀ k : ℕ, ζ k ∈ ball (0 : ℂ) 1 := fun k ↦
        TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_lt (hzb k)
      have hζ_norm : ∀ k : ℕ, ‖ζ k‖ = TauCeti.pseudoHyperbolicExpr w (z k) := fun k ↦ by
        rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
      have hζ_sep : ∀ k : ℕ,
          (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (ζ j.1) (ζ k)) ∧
            δ₀ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (ζ j.1) (ζ k) := fun k ↦ by
        have heq : (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (ζ j.1) (ζ k)) =
            (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) :=
          funext fun j ↦ TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one
            hw_lt (hzb j.1) (hzb k)
        rw [heq]; exact ⟨(hprod k).1, (min_le_left _ _).trans (hprod k).2⟩
      have hζ_bl : Complex.IsBlaschkeSeq ζ :=
        (Complex.isUniformlySeparatedSeq_iff.mpr ⟨hζ_ball, δ₀, hδ₀_pos, hζ_sep⟩).isBlaschkeSeq
      have hsum_1 : Summable (fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k)) := by
        simpa only [hζ_norm] using (Complex.isBlaschkeSeq_iff.mp hζ_bl).2
      have htsum_1 : (∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z k))) ≤
          8 + 232 * Real.log (1 / δ₀) := by
        simpa only [hζ_norm] using
          Complex.tsum_one_sub_norm_le_of_isUniformlySeparatedSeq hδ₀_pos hδ₀_le hζ_ball hζ_sep
      have hnn : ∀ k : ℕ, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 := fun k ↦
        sub_nonneg.mpr <| sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) |>.mpr
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hzb k)).le
      have hle2 : ∀ k : ℕ, 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 ≤
          2 * (1 - TauCeti.pseudoHyperbolicExpr w (z k)) := fun k ↦ by
        nlinarith [(TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hzb k)).le,
          TauCeti.pseudoHyperbolicExpr_nonneg w (z k)]
      have hsum_sq := (hsum_1.mul_left 2).of_nonneg_of_le hnn hle2
      exact ⟨hsum_sq, (hsum_sq.tsum_le_tsum hle2 (hsum_1.mul_left 2)).trans
        (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left htsum_1 zero_le_two))⟩
    exact Complex.isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson
      hsep.isWeaklySeparatedSeq hcarl
  · intro hinterp
    have hinj : Function.Injective z := hinterp.injective
    obtain ⟨hzb, hint⟩ := Complex.isHInftyInterpolatingSeq_iff.mp hinterp
    let resLM : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ :=
      { toFun := fun F ↦ BoundedContinuousFunction.ofNormedAddCommGroup
          (fun k : ℕ ↦ F.1 ⟨z k, hzb k⟩) continuous_of_discreteTopology ‖F‖
          (fun k ↦ BoundedContinuousFunction.norm_coe_le_norm F.1 ⟨z k, hzb k⟩)
        map_add' := fun _ _ ↦ by ext k; rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
    let R : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
      resLM.mkContinuous 1 fun F ↦ by
        rw [one_mul]
        exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun k ↦
          BoundedContinuousFunction.norm_coe_le_norm F.1 ⟨z k, hzb k⟩
    have hsurj : Function.Surjective R := fun y ↦ by
      obtain ⟨φ, hφ_bh, hφ_eq⟩ := hint y
        ⟨‖y‖, fun k ↦ BoundedContinuousFunction.norm_coe_le_norm y k⟩
      exact ⟨Complex.toHInftyBanachAlg hφ_bh, by ext k; exact hφ_eq k⟩
    obtain ⟨C, hC_pos, hpre⟩ := R.exists_preimage_norm_le hsurj
    refine Complex.isUniformlySeparatedSeq_iff.mpr ⟨hzb, C⁻¹, inv_pos.mpr hC_pos, fun n ↦ ?_⟩
    let e_n : BoundedContinuousFunction ℕ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun k : ℕ ↦ if k = n then (1 : ℂ) else 0) continuous_of_discreteTopology 1
      (fun k ↦ by split_ifs <;> simp)
    have hen_norm : ‖e_n‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
      change ‖if k = n then (1 : ℂ) else 0‖ ≤ 1; split_ifs <;> simp
    obtain ⟨Fn, hFn_eq, hFn_norm⟩ := hpre e_n
    have hFn_le : ‖Fn‖ ≤ C := hFn_norm.trans (by nlinarith)
    have hFn_val : ∀ k : ℕ, Complex.bcfZeroExtend Fn.1 (z k) = if k = n then 1 else 0 := fun k ↦ by
      rw [Complex.bcfZeroExtend_of_mem Fn.1 (hzb k)]; exact DFunLike.congr_fun hFn_eq k
    refine multipliable_and_le_tprod_of_finset_ge
      (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.1) (hzb n)).le)
      (inv_pos.mpr hC_pos) fun s ↦ (inv_le_iff_one_le_mul₀' hC_pos).mpr ?_
    simpa [hFn_val n] using norm_le_mul_finset_prod_ph hzb hinj s
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend Fn).differentiableOn
      (fun w _ ↦ (Complex.norm_bcfZeroExtend_le_norm Fn w).trans hFn_le)
      (fun j _ ↦ by simp [hFn_val j.1, j.2])

/-- Equivalence between `IsInterpolatingBlaschke (blaschkeInner u hz)` and
`Complex.IsHInftyInterpolatingSeq z`. -/
theorem isInterpolatingBlaschke_blaschkeInner_iff_isHInftyInterpolatingSeq
    (u : Circle) {z : ℕ → ℂ} (hz : Complex.IsBlaschkeSeq z) :
    IsInterpolatingBlaschke (blaschkeInner u hz) ↔ Complex.IsHInftyInterpolatingSeq z :=
  (isInterpolatingBlaschke_blaschkeInner_iff u hz).trans
    isUniformlySeparatedSeq_iff_isHInftyInterpolatingSeq

/-- Closed Stolz domain $\{z \in B(0, 1) : |1 - \bar{\xi} z| \le C (1 - |z|)\}$ at boundary point
$\xi \in \mathbb{C}$ with aperture constant $C \in \mathbb{R}$. -/
def stolzDomain (ξ : ℂ) (C : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ ‖1 - starRingEnd ℂ ξ * z‖ ≤ C * (1 - ‖z‖)}

/-- Explicit set-builder formula for `stolzDomain`. -/
theorem stolzDomain_def (ξ : ℂ) (C : ℝ) :
    stolzDomain ξ C =
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ ‖1 - starRingEnd ℂ ξ * z‖ ≤ C * (1 - ‖z‖)} := rfl

/-- Membership characterization for `stolzDomain`. -/
@[simp, grind =]
theorem mem_stolzDomain_iff {ξ : ℂ} {C : ℝ} {z : ℂ} :
    z ∈ stolzDomain ξ C ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖1 - starRingEnd ℂ ξ * z‖ ≤ C * (1 - ‖z‖) :=
  Iff.rfl

/-- For unimodular $|\xi| = 1$, membership in `stolzDomain ξ C` is equivalent to
$z \in B(0, 1) \land \|z - \xi\| \le C (1 - \|z\|)$. -/
theorem mem_stolzDomain_iff_norm_sub_le {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (C : ℝ) :
    z ∈ stolzDomain ξ C ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖z - ξ‖ ≤ C * (1 - ‖z‖) := by
  have hmul : ξ * (1 - starRingEnd ℂ ξ * z) = ξ - z := by
    rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow, one_mul]
  rw [mem_stolzDomain_iff, show ‖1 - starRingEnd ℂ ξ * z‖ = ‖z - ξ‖ by
    rw [norm_sub_rev z ξ, ← hmul, norm_mul, hξ, one_mul]]

/-- Sublevel set $\Omega_u(\eta) := \{z \in B(0, 1) : |u(z)| < \eta\}$ of an inner function
$u \in \mathcal{F}$. -/
def innerSublevelSet (u : InnerFunctionSpace) (η : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ ‖Complex.bcfZeroExtend u.1.1 z‖ < η}

/-- Membership characterization for `innerSublevelSet`. -/
@[simp, grind =]
theorem mem_innerSublevelSet_iff {u : InnerFunctionSpace} {η : ℝ} {z : ℂ} :
    z ∈ innerSublevelSet u η ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖Complex.bcfZeroExtend u.1.1 z‖ < η :=
  Iff.rfl

/-- An inner function $u \in \mathcal{F}$ is *one-component* if there exists $\eta \in (0, 1)$
such that the sublevel set $\Omega_u(\eta) = \{z \in B(0, 1) : |u(z)| < \eta\}$ is connected. -/
def IsOneComponentInner (u : InnerFunctionSpace) : Prop :=
  ∃ η ∈ Set.Ioo (0 : ℝ) 1, IsConnected (innerSublevelSet u η)

/-- Explicit propositional formula for `IsOneComponentInner`. -/
theorem isOneComponentInner_def (u : InnerFunctionSpace) :
    IsOneComponentInner u = ∃ η ∈ Set.Ioo (0 : ℝ) 1, IsConnected (innerSublevelSet u η) := rfl

/-- Definitional characterization of `IsOneComponentInner`. -/
@[simp, grind =]
theorem isOneComponentInner_iff {u : InnerFunctionSpace} :
    IsOneComponentInner u ↔ ∃ η ∈ Set.Ioo (0 : ℝ) 1, IsConnected (innerSublevelSet u η) := Iff.rfl

/-- Positive sanity check: the coordinate inner function $z \mapsto z$ is one-component since
$\Omega_z(\frac{1}{2}) = B(0, \frac{1}{2})$ is convex and nonempty. -/
theorem isOneComponentInner_coordInner : IsOneComponentInner coordInner := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have heq : innerSublevelSet coordInner (1 / 2) = ball (0 : ℂ) (1 / 2) := Set.ext fun z ↦ by
    simp only [mem_innerSublevelSet_iff, coe_coordInner, mem_ball_zero_iff]
    exact ⟨fun ⟨hz, hlt⟩ ↦ by rwa [Complex.bcfZeroExtend_hInftyCoord_of_mem
        (mem_ball_zero_iff.mpr hz)] at hlt,
      fun hz ↦ ⟨by linarith, by rwa [Complex.bcfZeroExtend_hInftyCoord_of_mem
        (mem_ball_zero_iff.mpr (by linarith))]⟩⟩
  exact heq ▸ (convex_ball (0 : ℂ) (1 / 2)).isConnected ⟨0, mem_ball_self (by norm_num)⟩

/-! ### 3. Cayley transform, strip cones $SC$, and right-half-plane strips $SL$ -/

/-- The Cayley fractional linear transformation $\varphi_\xi(z) := \frac{\xi + z}{\xi - z}$ sending
$B(0, 1)$ onto the open right half-plane $\{w \in \mathbb{C} : \mathrm{Re}\,w > 0\}$ for
$|\xi| = 1$. -/
noncomputable def cayleyAt (ξ z : ℂ) : ℂ := (ξ + z) / (ξ - z)

/-- Explicit formula for `cayleyAt`. -/
@[simp, grind =]
theorem cayleyAt_apply (ξ z : ℂ) : cayleyAt ξ z = (ξ + z) / (ξ - z) := rfl

/-- The standard Cayley transform $\varphi(z) := \varphi_1(z) = \frac{1 + z}{1 - z}$. -/
noncomputable def cayley (z : ℂ) : ℂ := cayleyAt 1 z

/-- Explicit formula for `cayley`. -/
theorem cayley_def (z : ℂ) : cayley z = cayleyAt 1 z := rfl

/-- Pointwise evaluation of `cayley`. -/
@[simp, grind =]
theorem cayley_apply (z : ℂ) : cayley z = (1 + z) / (1 - z) := rfl

/-- Inverse Cayley transformation $\varphi_\xi^{-1}(w) := \xi \frac{w - 1}{w + 1}$. -/
noncomputable def cayleyAtInv (ξ w : ℂ) : ℂ := ξ * ((w - 1) / (w + 1))

/-- Explicit formula for `cayleyAtInv`. -/
@[simp, grind =]
theorem cayleyAtInv_apply (ξ w : ℂ) : cayleyAtInv ξ w = ξ * ((w - 1) / (w + 1)) := rfl

/-- Rotational covariance $\varphi_\xi(\xi z) = \varphi(z)$ for $\xi \ne 0$. -/
theorem cayleyAt_mul (ξ z : ℂ) (hξ : ξ ≠ 0) : cayleyAt ξ (ξ * z) = cayley z := by
  simp only [cayley_apply, cayleyAt_apply]
  rw [show ξ + ξ * z = ξ * (1 + z) by ring, show ξ - ξ * z = ξ * (1 - z) by ring,
    mul_div_mul_left _ _ hξ]

/-- Rotational reduction $\varphi_\xi(z) = \varphi(\bar{\xi} z)$ for unimodular $|\xi| = 1$. -/
theorem cayleyAt_eq_cayley_conj_mul {ξ : ℂ} (hξ : ‖ξ‖ = 1) (z : ℂ) :
    cayleyAt ξ z = cayley (starRingEnd ℂ ξ * z) := by
  have hne : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [← cayleyAt_mul ξ (starRingEnd ℂ ξ * z) hne,
    show ξ * (starRingEnd ℂ ξ * z) = z by
      rw [← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow, one_mul]]

/-- Nonvanishing of $\xi - z$ for $|\xi| = 1$ and $z \in B(0, 1)$. -/
theorem sub_ne_zero_of_norm_eq_one_of_mem_ball {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) : ξ - z ≠ 0 := fun h ↦ by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [← sub_eq_zero.mp h, hξ] at hz_lt; exact lt_irrefl 1 hz_lt

/-- Real-part identity $\mathrm{Re}\,\varphi_\xi(z) = \frac{1 - |z|^2}{|\xi - z|^2}$ for
$|\xi| = 1$. -/
theorem re_cayleyAt {ξ z : ℂ} (hξ : ‖ξ‖ = 1) :
    (cayleyAt ξ z).re = (1 - ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2 := by
  rw [cayleyAt_apply, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← mul_assoc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hexp : (ξ + z) * starRingEnd ℂ (ξ - z) =
      ξ * starRingEnd ℂ ξ - z * starRingEnd ℂ z +
        (z * starRingEnd ℂ ξ - starRingEnd ℂ (z * starRingEnd ℂ ξ)) := by
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [hexp, Complex.mul_conj', Complex.mul_conj', hξ, Complex.ofReal_one, one_pow]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.conj_re, sub_self, add_zero, div_eq_mul_inv]

/-- Left inverse identity $\varphi_\xi^{-1}(\varphi_\xi(z)) = z$ for $\xi \ne 0$ and $\xi - z \ne
0$. -/
theorem cayleyAtInv_cayleyAt {ξ z : ℂ} (hξ : ξ ≠ 0) (hz : ξ - z ≠ 0) :
    cayleyAtInv ξ (cayleyAt ξ z) = z := by
  simp only [cayleyAtInv_apply, cayleyAt_apply]
  rw [show (ξ + z) / (ξ - z) + 1 = 2 * ξ / (ξ - z) by rw [div_add_one hz]; congr 1; ring,
    show (ξ + z) / (ξ - z) - 1 = 2 * z / (ξ - z) by rw [div_sub_one hz]; congr 1; ring,
    div_div_div_cancel_right₀ hz]
  field_simp [hξ]

/-- Right inverse identity $\varphi_\xi(\varphi_\xi^{-1}(w)) = w$ for $\xi \ne 0$ and $w + 1 \ne
0$. -/
theorem cayleyAt_cayleyAtInv {ξ w : ℂ} (hξ : ξ ≠ 0) (hw : w + 1 ≠ 0) :
    cayleyAt ξ (cayleyAtInv ξ w) = w := by
  simp only [cayleyAt_apply, cayleyAtInv_apply]
  rw [show ξ + ξ * ((w - 1) / (w + 1)) = ξ * (2 * w / (w + 1)) by
      rw [← mul_one_add, one_add_div hw]; congr 2; ring,
    show ξ - ξ * ((w - 1) / (w + 1)) = ξ * (2 / (w + 1)) by
      rw [← mul_one_sub, one_sub_div hw]; congr 2; ring,
    mul_div_mul_left _ _ hξ, div_div_div_cancel_right₀ hw]
  ring

/-- The Cayley transform $\varphi_\xi$ maps $B(0, 1)$ bijectively onto the open right half-plane
$\{w \in \mathbb{C} : \mathrm{Re}\,w > 0\}$ when $|\xi| = 1$. -/
theorem bijOn_cayleyAt_ball {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    Set.BijOn (cayleyAt ξ) (ball (0 : ℂ) 1) {w : ℂ | 0 < w.re} := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · change 0 < (cayleyAt ξ z).re; rw [re_cayleyAt hξ]
    exact div_pos (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z])
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz)) 2)
  · rw [← cayleyAtInv_cayleyAt hξ0 (sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz₁),
      ← cayleyAtInv_cayleyAt hξ0 (sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz₂), heq]
  · change 0 < w.re at hw
    have hw1 : w + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    refine ⟨cayleyAtInv ξ w, ?_, cayleyAt_cayleyAtInv hξ0 hw1⟩
    have hpos_den : 0 < ‖w + 1‖ := norm_pos_iff.mpr hw1
    rw [mem_ball_zero_iff, cayleyAtInv_apply, norm_mul, hξ, one_mul, norm_div,
      div_lt_one hpos_den, ← sq_lt_sq₀ (norm_nonneg _) hpos_den.le,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    nlinarith

/-- Exact slope identity $\frac{\mathrm{Im}\,z}{1 - \mathrm{Re}\,z} =
\frac{\mathrm{Im}\,\varphi(z)}{\mathrm{Re}\,\varphi(z) + 1}$ for every $z \in B(0, 1)$. -/
theorem im_div_one_sub_re_eq_cayley {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z.im / (1 - z.re) = (cayley z).im / ((cayley z).re + 1) := by
  have hz1 : 1 - z ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball norm_one hz
  set w := cayley z
  have hw1 : w + 1 ≠ 0 := by
    have hw_pos : 0 < w.re := (bijOn_cayleyAt_ball norm_one).mapsTo hz
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have h1z : 1 - z = (((2 / ‖w + 1‖ ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (w + 1) := by
    have hz_eq : z = cayleyAtInv 1 w := (cayleyAtInv_cayleyAt one_ne_zero hz1).symm
    have hdiv : 1 - z = 2 / (w + 1) := by
      rw [hz_eq, cayleyAtInv_apply, one_mul, one_sub_div hw1]; congr 1; ring
    rw [hdiv, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hre : 1 - z.re = (2 / ‖w + 1‖ ^ 2) * (w.re + 1) := by
    have := congrArg Complex.re h1z
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul] at this
    simpa using this
  have him : z.im = (2 / ‖w + 1‖ ^ 2) * w.im := by
    have := congrArg Complex.im h1z
    rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.im_ofReal_mul] at this
    have hcj : (starRingEnd ℂ (w + 1)).im = -w.im := by simp
    rw [hcj] at this; linarith
  rw [him, hre, mul_div_mul_left _ _
    (div_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw1)))]

/-- Boundary circular arc $J(\xi, \theta, T) := \{z \in B(0, 1) : |z - (1 - T e^{i\theta})\xi| =
|T|\}$ in the open unit disk. -/
def stripConeArc (ξ : ℂ) (θ T : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
    ‖z - (1 - (T : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * ξ‖ = |T|}

/-- Membership characterization for `stripConeArc`. -/
@[simp, grind =]
theorem mem_stripConeArc_iff {ξ : ℂ} {θ T : ℝ} {z : ℂ} :
    z ∈ stripConeArc ξ θ T ↔ z ∈ ball (0 : ℂ) 1 ∧
      ‖z - (1 - (T : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * ξ‖ = |T| := Iff.rfl

/-- Intercept $c(\theta, T) := \cot\theta - \frac{1}{T \sin\theta}$ of the straight line
$y - \tan(\frac{\pi}{2} - \theta) x - c(\theta, T) = 0$ corresponding to `stripConeArc ξ θ T`
under $\varphi_\xi$. -/
noncomputable def stripLineIntercept (θ T : ℝ) : ℝ :=
  Real.cot θ - 1 / (T * Real.sin θ)

/-- Explicit formula for `stripLineIntercept`. -/
@[simp, grind =]
theorem stripLineIntercept_apply (θ T : ℝ) :
    stripLineIntercept θ T = Real.cot θ - 1 / (T * Real.sin θ) := rfl

/-- Right-half-plane strip region $SL(\alpha, c_1, c_2) := \{w \in \mathbb{C} : \mathrm{Re}\,w > 0
\land \mathrm{Im}\,w - \tan\alpha \cdot \mathrm{Re}\,w \in \mathrm{uIcc}(c_1, c_2)\}$ bounded by
two parallel lines at angle $\alpha$ to the real axis. -/
def stripRegion (α c₁ c₂ : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.re ∧ w.im - Real.tan α * w.re ∈ Set.uIcc c₁ c₂}

/-- Membership characterization for `stripRegion`. -/
@[simp, grind =]
theorem mem_stripRegion_iff {α c₁ c₂ : ℝ} {w : ℂ} :
    w ∈ stripRegion α c₁ c₂ ↔ 0 < w.re ∧ w.im - Real.tan α * w.re ∈ Set.uIcc c₁ c₂ := Iff.rfl

/-- Strip cone $SC(\xi, \theta, T_1, T_2) \subseteq B(0, 1)$ bounded by the circular arcs $J_1$,
$J_2$ and $\partial\mathbb{D} \setminus \{\xi\}$. -/
def stripCone (ξ : ℂ) (θ T₁ T₂ : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
    (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re ∈ Set.uIcc (1 / T₁) (1 / T₂)}

/-- Explicit set-builder formula for `stripCone`. -/
theorem stripCone_def (ξ : ℂ) (θ T₁ T₂ : ℝ) :
    stripCone ξ θ T₁ T₂ =
      {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧
        (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re ∈
          Set.uIcc (1 / T₁) (1 / T₂)} := rfl

/-- Membership characterization for `stripCone`. -/
@[simp, grind =]
theorem mem_stripCone_iff {ξ : ℂ} {θ T₁ T₂ : ℝ} {z : ℂ} :
    z ∈ stripCone ξ θ T₁ T₂ ↔ z ∈ ball (0 : ℂ) 1 ∧
      (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re ∈
        Set.uIcc (1 / T₁) (1 / T₂) := Iff.rfl

/-- Every strip cone is contained in the open unit disk $B(0, 1)$. -/
theorem stripCone_subset_ball (ξ : ℂ) (θ T₁ T₂ : ℝ) :
    stripCone ξ θ T₁ T₂ ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1

/-- Rotational covariance of strip cones: $z \in SC(\xi, \theta, T_1, T_2) \iff \bar{\xi} z \in
SC(1, \theta, T_1, T_2)$ when $|\xi| = 1$. -/
theorem mem_stripCone_iff_conj_mul_mem {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (θ T₁ T₂ : ℝ) :
    z ∈ stripCone ξ θ T₁ T₂ ↔ starRingEnd ℂ ξ * z ∈ stripCone 1 θ T₁ T₂ := by
  have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hball : starRingEnd ℂ ξ * z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Complex.norm_conj, hξ, one_mul]
  have hquot : 2 * (1 : ℂ) / (1 - starRingEnd ℂ ξ * z) = 2 * ξ / (ξ - z) := by
    have hmul : ξ * (1 - starRingEnd ℂ ξ * z) = ξ - z := by
      rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hξ, Complex.ofReal_one, one_pow,
        one_mul]
    rw [← hmul, mul_one]
    have : 2 * ξ / (ξ * (1 - starRingEnd ℂ ξ * z)) =
        (ξ * 2) / (ξ * (1 - starRingEnd ℂ ξ * z)) := by ring
    rw [this, mul_div_mul_left _ _ hξ0]
  simp only [mem_stripCone_iff, hball, hquot]

/-- Circle-to-reciprocal parameter identity on $B(0, 1)$: for $|\xi| = 1$ and $T \ne 0$, a disk
point $z \in B(0, 1)$ lies on the circular arc `stripConeArc ξ θ T` if and only if
$\mathrm{Re}(e^{i\theta} \frac{2\xi}{\xi - z}) = \frac{1}{T}$. -/
theorem mem_stripConeArc_iff_re_eq {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (θ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    z ∈ stripConeArc ξ θ T ↔
      z ∈ ball (0 : ℂ) 1 ∧
        (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re = 1 / T := by
  rw [mem_stripConeArc_iff]
  refine and_congr_right fun hz ↦ ?_
  have hsub_ne : ξ - z ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz
  have hnsq_pos : 0 < ‖ξ - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hsub_ne) 2
  set u := Complex.exp ((θ : ℂ) * Complex.I) * ξ
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hξ, one_mul]
  have hvec : z - (1 - (T : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * ξ =
      -((ξ - z) - (T : ℂ) * u) := by
    dsimp only [u]; ring
  have hnorm_sq : ‖(ξ - z) - (T : ℂ) * u‖ ^ 2 =
      ‖ξ - z‖ ^ 2 - 2 * T * (u * starRingEnd ℂ (ξ - z)).re + T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hu_norm, one_pow,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, map_mul, Complex.conj_ofReal]
    have hre_comm : ((ξ - z) * (↑T * starRingEnd ℂ u)).re =
        T * (u * starRingEnd ℂ (ξ - z)).re := by
      have hc : (ξ - z) * starRingEnd ℂ u = starRingEnd ℂ (u * starRingEnd ℂ (ξ - z)) := by
        simp [mul_comm]
      have : (ξ - z) * (↑T * starRingEnd ℂ u) = ↑T * ((ξ - z) * starRingEnd ℂ u) := by ring
      rw [this, Complex.re_ofReal_mul, hc, Complex.conj_re]
    rw [hre_comm]; ring
  have hre_quot : (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re =
      2 * (u * starRingEnd ℂ (ξ - z)).re / ‖ξ - z‖ ^ 2 := by
    have hq : Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z)) =
        (2 : ℂ) * (u / (ξ - z)) := by dsimp only [u]; ring
    rw [hq, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, ← mul_assoc, ← mul_assoc]
    have : (2 : ℂ) * u * starRingEnd ℂ (ξ - z) * ((‖ξ - z‖ ^ 2)⁻¹ : ℝ) =
        ((2 : ℝ) : ℂ) * (((‖ξ - z‖ ^ 2)⁻¹ : ℝ) : ℂ) * (u * starRingEnd ℂ (ξ - z)) := by
      push_cast; ring
    rw [this, mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, div_eq_mul_inv]
    ring
  rw [hvec, norm_neg, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg T), sq_abs, hnorm_sq, hre_quot]
  constructor
  · intro heq
    have hlin : ‖ξ - z‖ ^ 2 = 2 * T * (u * starRingEnd ℂ (ξ - z)).re := by linarith
    rw [div_eq_div_iff hnsq_pos.ne' hT]; linarith
  · intro heq
    rw [div_eq_div_iff hnsq_pos.ne' hT] at heq; linarith

/-- When $T_1 = T_2 = T \ne 0$ and $|\xi| = 1$, the strip cone $SC(\xi, \theta, T, T)$ reduces to
the single circular arc $J_1 = J_2 = \mathrm{stripConeArc}\;\xi\;\theta\;T$. -/
theorem stripCone_same {ξ : ℂ} (hξ : ‖ξ‖ = 1) (θ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    stripCone ξ θ T T = stripConeArc ξ θ T := by
  ext z
  rw [mem_stripCone_iff, Set.uIcc_self, Set.mem_singleton_iff, mem_stripConeArc_iff_re_eq hξ θ hT]

/-- Left boundary arc containment $J_1 \subseteq SC(\xi, \theta, T_1, T_2)$. -/
theorem stripConeArc_left_subset {ξ : ℂ} (hξ : ‖ξ‖ = 1) (θ : ℝ) {T₁ : ℝ} (hT₁ : T₁ ≠ 0)
    (T₂ : ℝ) : stripConeArc ξ θ T₁ ⊆ stripCone ξ θ T₁ T₂ := by
  intro z hz
  rw [mem_stripConeArc_iff_re_eq hξ θ hT₁] at hz
  exact ⟨hz.1, hz.2 ▸ Set.left_mem_uIcc⟩

/-- Right boundary arc containment $J_2 \subseteq SC(\xi, \theta, T_1, T_2)$. -/
theorem stripConeArc_right_subset {ξ : ℂ} (hξ : ‖ξ‖ = 1) (θ T₁ : ℝ) {T₂ : ℝ} (hT₂ : T₂ ≠ 0) :
    stripConeArc ξ θ T₂ ⊆ stripCone ξ θ T₁ T₂ := by
  intro z hz
  rw [mem_stripConeArc_iff_re_eq hξ θ hT₂] at hz
  exact ⟨hz.1, hz.2 ▸ Set.right_mem_uIcc⟩

/-- Same-sign circular-arc sweep characterization of `stripCone`: when $T_1 T_2 > 0$ and
$|\xi| = 1$, $z \in SC(\xi, \theta, T_1, T_2)$ if and only if $z \in \mathrm{stripConeArc}\;\xi\;
\theta\;t$ for some $t \in \mathrm{uIcc}(T_1, T_2)$. -/
theorem mem_stripCone_iff_arc_pos {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (θ : ℝ) {T₁ T₂ : ℝ}
    (hpos : 0 < T₁ * T₂) :
    z ∈ stripCone ξ θ T₁ T₂ ↔ ∃ t ∈ Set.uIcc T₁ T₂, z ∈ stripConeArc ξ θ t := by
  have hmin_max_pos : 0 < min T₁ T₂ * max T₁ T₂ := by
    rcases le_total T₁ T₂ with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle]
    · rwa [min_eq_right hle, max_eq_left hle, mul_comm]
  have hm_ne : min T₁ T₂ ≠ 0 := fun h ↦ by simp [h] at hmin_max_pos
  have hinv_le : 1 / max T₁ T₂ ≤ 1 / min T₁ T₂ := by
    rcases lt_or_gt_of_ne hm_ne with hm | hm
    · have hM : max T₁ T₂ < 0 := by nlinarith
      rw [le_div_iff_of_neg hm, div_mul_eq_mul_div, one_mul, le_div_iff_of_neg hM]
      linarith [min_le_max (a := T₁) (b := T₂)]
    · exact one_div_le_one_div_of_le hm min_le_max
  have hinv_uIcc : Set.uIcc (1 / T₁) (1 / T₂) = Set.Icc (1 / max T₁ T₂) (1 / min T₁ T₂) := by
    rcases le_total T₁ T₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hinv_le ⊢; exact Set.uIcc_of_ge hinv_le
    · rw [min_eq_right hle, max_eq_left hle] at hinv_le ⊢
      rw [Set.uIcc_comm]; exact Set.uIcc_of_ge hinv_le
  have huIcc_inv : ∀ u : ℝ, u ∈ Set.uIcc (1 / T₁) (1 / T₂) ↔
      u ≠ 0 ∧ 1 / u ∈ Set.uIcc T₁ T₂ := by
    intro u
    rw [hinv_uIcc, Set.uIcc, Set.mem_Icc, Set.mem_Icc]
    rcases lt_or_gt_of_ne hm_ne with hm | hm
    · have hM : max T₁ T₂ < 0 := by nlinarith
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hne, h1, h2⟩ ↦ ?_⟩
      · have hu_neg : u < 0 := h2.trans_lt (one_div_neg.mpr hm)
        exact ⟨hu_neg.ne,
          (le_div_iff_of_neg hu_neg).mpr (by linarith [(le_div_iff_of_neg hm).mp h2]),
          (div_le_iff_of_neg hu_neg).mpr (by linarith [(div_le_iff_of_neg hM).mp h1])⟩
      · have hu_neg : u < 0 := (lt_or_gt_of_ne hne).resolve_right fun hgt ↦
          by linarith [one_div_pos.mpr hgt]
        exact ⟨(div_le_iff_of_neg hM).mpr (by linarith [(div_le_iff_of_neg hu_neg).mp h2]),
          (le_div_iff_of_neg hm).mpr (by linarith [(le_div_iff_of_neg hu_neg).mp h1])⟩
    · have hM : 0 < max T₁ T₂ := by nlinarith
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨_, h1, h2⟩ ↦ ?_⟩
      · have hu_pos : 0 < u := (one_div_pos.mpr hM).trans_le h1
        exact ⟨hu_pos.ne', (le_one_div hm hu_pos).mpr h2, (one_div_le hu_pos hM).mpr h1⟩
      · have hu_pos : 0 < u := one_div_pos.mp (hm.trans_le h1)
        exact ⟨(one_div_le hu_pos hM).mp h2, (le_one_div hm hu_pos).mp h1⟩
  rw [mem_stripCone_iff, huIcc_inv]
  refine ⟨fun ⟨hz, hne, ht_mem⟩ ↦ ⟨_, ht_mem,
    (mem_stripConeArc_iff_re_eq hξ θ (one_div_ne_zero hne)).mpr ⟨hz, by rw [one_div_one_div]⟩⟩,
    fun ⟨t, ht_mem, hza⟩ ↦ ?_⟩
  have ht0 : t ≠ 0 := by rintro rfl; rw [Set.uIcc, Set.mem_Icc] at ht_mem; nlinarith
  rw [mem_stripConeArc_iff_re_eq hξ θ ht0] at hza
  exact ⟨hza.1, hza.2 ▸ one_div_ne_zero ht0, by rwa [hza.2, one_div_one_div]⟩

/-- Opposite-sign circular-arc and chord sweep characterization of `stripCone`: when $T_1 T_2 < 0$
and $|\xi| = 1$, $z \in SC(\xi, \theta, T_1, T_2)$ if and only if $z \in B(0, 1)$ lies either on
the limiting chord $\mathrm{Re}(e^{i\theta} \frac{2\xi}{\xi - z}) = 0$ ($t = \pm\infty$) or on
`stripConeArc ξ θ t` for some $t$ outside $(\min(T_1, T_2), \max(T_1, T_2))$. -/
theorem mem_stripCone_iff_arc_or_chord_neg {ξ z : ℂ} (hξ : ‖ξ‖ = 1) (θ : ℝ) {T₁ T₂ : ℝ}
    (hneg : T₁ * T₂ < 0) :
    z ∈ stripCone ξ θ T₁ T₂ ↔
      (z ∈ ball (0 : ℂ) 1 ∧
        (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re = 0) ∨
        ∃ t : ℝ, (t ≤ min T₁ T₂ ∨ max T₁ T₂ ≤ t) ∧ z ∈ stripConeArc ξ θ t := by
  have hm_neg : min T₁ T₂ < 0 := by
    by_contra hge
    linarith [mul_nonneg ((not_lt.mp hge).trans (min_le_left _ _))
      ((not_lt.mp hge).trans (min_le_right _ _))]
  have hM_pos : 0 < max T₁ T₂ := by
    by_contra hle
    linarith [mul_nonneg_of_nonpos_of_nonpos ((le_max_left _ _).trans (not_lt.mp hle))
      ((le_max_right _ _).trans (not_lt.mp hle))]
  have huIcc_eq : Set.uIcc (1 / T₁) (1 / T₂) = Set.Icc (1 / min T₁ T₂) (1 / max T₁ T₂) := by
    have hle_inv : 1 / min T₁ T₂ ≤ 1 / max T₁ T₂ :=
      (one_div_neg.mpr hm_neg).le.trans (one_div_pos.mpr hM_pos).le
    rcases le_total T₁ T₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hle_inv ⊢; exact Set.uIcc_of_le hle_inv
    · rw [min_eq_right hle, max_eq_left hle] at hle_inv ⊢
      rw [Set.uIcc_comm]; exact Set.uIcc_of_le hle_inv
  rw [mem_stripCone_iff, huIcc_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hz, h1, h2⟩
    set u := (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re
    rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
    · exact Or.inr ⟨1 / u, Or.inl ((div_le_iff_of_neg hu_neg).mpr
        (by linarith [(div_le_iff_of_neg hm_neg).mp h1])),
        (mem_stripConeArc_iff_re_eq hξ θ (one_div_ne_zero hu_neg.ne)).mpr
          ⟨hz, by rw [one_div_one_div]⟩⟩
    · exact Or.inl ⟨hz, hu0⟩
    · exact Or.inr ⟨1 / u, Or.inr ((le_one_div hM_pos hu_pos).mpr h2),
        (mem_stripConeArc_iff_re_eq hξ θ (one_div_ne_zero hu_pos.ne')).mpr
          ⟨hz, by rw [one_div_one_div]⟩⟩
  · rintro (⟨hz, hu0⟩ | ⟨t, ht_out, hza⟩)
    · exact ⟨hz, hu0 ▸ (one_div_neg.mpr hm_neg).le, hu0 ▸ (one_div_pos.mpr hM_pos).le⟩
    · rcases ht_out with ht_le | ht_ge
      · have ht_neg : t < 0 := ht_le.trans_lt hm_neg
        rw [mem_stripConeArc_iff_re_eq hξ θ ht_neg.ne] at hza
        refine ⟨hza.1, ?_, (hza.2 ▸ (one_div_neg.mpr ht_neg).le).trans (one_div_pos.mpr hM_pos).le⟩
        rw [hza.2, div_le_iff_of_neg hm_neg, div_mul_eq_mul_div, one_mul,
          div_le_iff_of_neg ht_neg]; linarith
      · have ht_pos : 0 < t := hM_pos.trans_le ht_ge
        rw [mem_stripConeArc_iff_re_eq hξ θ ht_pos.ne'] at hza
        exact ⟨hza.1, (one_div_neg.mpr hm_neg).le.trans (hza.2 ▸ (one_div_pos.mpr ht_pos).le),
          hza.2 ▸ one_div_le_one_div_of_le hM_pos ht_ge⟩

/-- Line equation equivalence linking $\mathrm{Re}(e^{i\theta}(w + 1))$ and
$w.\mathrm{im} - \tan(\frac{\pi}{2} - \theta) w.\mathrm{re}$ for $\theta \in (0, \pi)$. -/
private lemma cayley_line_intercept_identity {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (w : ℂ) :
    w.im - Real.tan (Real.pi / 2 - θ) * w.re =
      Real.cot θ - (Complex.exp ((θ : ℂ) * Complex.I) * (w + 1)).re / Real.sin θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot, Real.cot_eq_cos_div_sin]
  have hexp_re : (Complex.exp ((θ : ℂ) * Complex.I) * (w + 1)).re =
      Real.cos θ * (w.re + 1) - Real.sin θ * w.im := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  rw [hexp_re]; field_simp [hsin]; ring

/-- For $|\xi| = 1$, $\theta \in (0, \pi)$, and $T_1, T_2 \ne 0$, a point $z \in B(0, 1)$ belongs
to $SC(\xi, \theta, T_1, T_2)$ if and only if $\varphi_\xi(z)$ belongs to
$SL(\frac{\pi}{2} - \theta, c(\theta, T_1), c(\theta, T_2))$. -/
theorem mem_stripCone_iff_cayleyAt_mem_stripRegion {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) (T₁ T₂ : ℝ) :
    z ∈ stripCone ξ θ T₁ T₂ ↔
      z ∈ ball (0 : ℂ) 1 ∧
        cayleyAt ξ z ∈
          stripRegion (Real.pi / 2 - θ) (stripLineIntercept θ T₁) (stripLineIntercept θ T₂) := by
  rw [mem_stripCone_iff]; refine and_congr_right fun hz ↦ ?_
  have hsub_ne : ξ - z ≠ 0 := sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz
  have hw_pos : 0 < (cayleyAt ξ z).re := (bijOn_cayleyAt_ball hξ).mapsTo hz
  have hw1 : cayleyAt ξ z + 1 = 2 * ξ / (ξ - z) := by
    rw [cayleyAt_apply, div_add_one hsub_ne]; congr 1; ring
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  rw [mem_stripRegion_iff, and_iff_right hw_pos, cayley_line_intercept_identity hθ, hw1]
  set u := (Complex.exp ((θ : ℂ) * Complex.I) * (2 * ξ / (ξ - z))).re
  have hanti : Antitone (fun x : ℝ ↦ Real.cot θ - x / Real.sin θ) := fun x y hxy ↦ by
    linarith [div_le_div_of_nonneg_right hxy hsin_pos.le]
  have haff : ∀ {a b : ℝ}, a ≤ b →
      (Real.cot θ - u / Real.sin θ ∈ Set.uIcc (Real.cot θ - a / Real.sin θ)
        (Real.cot θ - b / Real.sin θ) ↔ u ∈ Set.uIcc a b) := fun hab ↦ by
    rw [Set.uIcc_of_ge (hanti hab), Set.uIcc_of_le hab, Set.mem_Icc, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_le_div_iff_of_pos_right hsin_pos).mp (by linarith),
      (div_le_div_iff_of_pos_right hsin_pos).mp (by linarith)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hanti h2, hanti h1⟩⟩
  rw [show stripLineIntercept θ T₁ = Real.cot θ - (1 / T₁) / Real.sin θ by
      rw [stripLineIntercept_apply]; ring,
    show stripLineIntercept θ T₂ = Real.cot θ - (1 / T₂) / Real.sin θ by
      rw [stripLineIntercept_apply]; ring]
  rcases le_total (1 / T₁) (1 / T₂) with hle | hle
  · exact (haff hle).symm
  · rw [Set.uIcc_comm (1 / T₁), Set.uIcc_comm (Real.cot θ - (1 / T₁) / Real.sin θ)]
    exact (haff hle).symm

/-- Analyticity of $\varphi_\xi$ on every strip cone $SC(\xi, \theta, T_1, T_2)$ when $|\xi| =
1$. -/
theorem differentiableOn_cayleyAt_stripCone {ξ : ℂ} (hξ : ‖ξ‖ = 1) (θ T₁ T₂ : ℝ) :
    DifferentiableOn ℂ (cayleyAt ξ) (stripCone ξ θ T₁ T₂) :=
  ((differentiableOn_const ξ).add differentiableOn_id).div
    ((differentiableOn_const ξ).sub differentiableOn_id) fun _ hz ↦
      sub_ne_zero_of_norm_eq_one_of_mem_ball hξ hz.1

/-- Analyticity of $\varphi_\xi^{-1}$ on every right-half-plane strip $SL(\alpha, c_1, c_2)$. -/
theorem differentiableOn_cayleyAtInv_stripRegion (ξ : ℂ) (α c₁ c₂ : ℝ) :
    DifferentiableOn ℂ (cayleyAtInv ξ) (stripRegion α c₁ c₂) :=
  (differentiableOn_const ξ).mul <|
    (differentiableOn_id.sub (differentiableOn_const 1)).div
      (differentiableOn_id.add (differentiableOn_const 1)) fun w hw h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
        linarith [hw.1]

/-- The Cayley transformation $\varphi_\xi$ is a bijection from the strip cone
$SC(\xi, \theta, T_1, T_2)$ onto the right-half-plane strip
$SL(\frac{\pi}{2} - \theta, c(\theta, T_1), c(\theta, T_2))$ for $|\xi| = 1$ and
$\theta \in (0, \pi)$. -/
theorem bijOn_cayleyAt_stripCone {ξ : ℂ} (hξ : ‖ξ‖ = 1) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (T₁ T₂ : ℝ) :
    Set.BijOn (cayleyAt ξ) (stripCone ξ θ T₁ T₂)
      (stripRegion (Real.pi / 2 - θ) (stripLineIntercept θ T₁) (stripLineIntercept θ T₂)) := by
  have hball := bijOn_cayleyAt_ball hξ
  refine ⟨fun z hz ↦ ((mem_stripCone_iff_cayleyAt_mem_stripRegion hξ hθ T₁ T₂).mp hz).2,
    hball.injOn.mono (stripCone_subset_ball ξ θ T₁ T₂), fun w hw ↦ ?_⟩
  obtain ⟨z, hz_ball, hzw⟩ := hball.surjOn hw.1
  exact ⟨z, (mem_stripCone_iff_cayleyAt_mem_stripRegion hξ hθ T₁ T₂).mpr ⟨hz_ball, hzw ▸ hw⟩, hzw⟩

/-! ### 4. Strip-cone Blaschke classes $\mathcal{H}_{SC}$, $\widetilde{\mathcal{H}}_{SC}$, and a
non-degenerate witness -/

/-- A zero sequence $z : \mathbb{N} \to \mathbb{C}$ satisfies the strip-cone conditions if it lies
in some strip cone $SC(\xi, \theta, T_1, T_2)$ ($|\xi| = 1$, $\theta \in (0, \pi)$,
$T_1, T_2 \ne 0$), $|\xi - z_n|$ decreases monotonically to $0$, and $\rho(z_n, z_{n+1}) \le
\delta < 1$ uniformly. -/
def IsStripConeZeroSeq (z : ℕ → ℂ) : Prop :=
  ∃ (ξ : ℂ) (θ T₁ T₂ : ℝ),
    ‖ξ‖ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
      (∀ n, z n ∈ stripCone ξ θ T₁ T₂) ∧
      Antitone (fun n ↦ ‖ξ - z n‖) ∧
      Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ

/-- Explicit propositional formula for `IsStripConeZeroSeq`. -/
theorem isStripConeZeroSeq_def (z : ℕ → ℂ) :
    IsStripConeZeroSeq z =
      ∃ (ξ : ℂ) (θ T₁ T₂ : ℝ),
        ‖ξ‖ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
          (∀ n, z n ∈ stripCone ξ θ T₁ T₂) ∧
          Antitone (fun n ↦ ‖ξ - z n‖) ∧
          Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) ∧
          ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
            ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ := rfl

/-- Membership in the strip-cone Blaschke product class $\mathcal{H}_{SC} \subseteq \mathcal{F}$. -/
def MemStripConeBlaschkeClass (B : InnerFunctionSpace) : Prop :=
  ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsStripConeZeroSeq z

/-- Explicit propositional formula for `MemStripConeBlaschkeClass`. -/
theorem memStripConeBlaschkeClass_def (B : InnerFunctionSpace) :
    MemStripConeBlaschkeClass B =
      ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsStripConeZeroSeq z := rfl

/-- Definitional characterization of `MemStripConeBlaschkeClass`. -/
@[simp, grind =]
theorem memStripConeBlaschkeClass_iff {B : InnerFunctionSpace} :
    MemStripConeBlaschkeClass B ↔
      ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsStripConeZeroSeq z := Iff.rfl

/-- A sequence $z : \mathbb{N} \to \mathbb{C}$ is *fine* if it lies in a strip cone
$SC(\xi, \theta, T_1, T_2)$, $|\xi - z_n|$ decreases monotonically to $0$, consecutive
pseudo-hyperbolic distances lie in $[\varepsilon, \delta] \subset (0, 1)$, consecutive ratios
$\left|\frac{\xi - z_{n+1}}{\xi - z_n}\right|$ lie in $[C_1, C_2] \subset (0, 1)$ eventually with
$\sum_n |\xi - z_n| < \infty$, and $\mathrm{Re}\,\varphi_\xi(z_n)$ increases monotonically to
$+\infty$ with consecutive ratios in $[\widetilde{C}_1, \widetilde{C}_2] \subset (0, 1)$. -/
def IsFineZeroSeq (z : ℕ → ℂ) : Prop :=
  ∃ (ξ : ℂ) (θ T₁ T₂ : ℝ),
    ‖ξ‖ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
      (∀ n, z n ∈ stripCone ξ θ T₁ T₂) ∧
      Antitone (fun n ↦ ‖ξ - z n‖) ∧
      Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) ∧
      (∃ ε δ : ℝ, 0 < ε ∧ ε ≤ δ ∧ δ < 1 ∧
        ∀ n, ε ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
          TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ) ∧
      (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
        ∀ n ≥ N, C₁ ≤ ‖(ξ - z (n + 1)) / (ξ - z n)‖ ∧ ‖(ξ - z (n + 1)) / (ξ - z n)‖ ≤ C₂) ∧
      Summable (fun n ↦ ‖ξ - z n‖) ∧
      StrictMono (fun n ↦ (cayleyAt ξ (z n)).re) ∧
      Tendsto (fun n ↦ (cayleyAt ξ (z n)).re) atTop atTop ∧
      (∃ Ctilde₁ Ctilde₂ : ℝ, 0 < Ctilde₁ ∧ Ctilde₁ ≤ Ctilde₂ ∧ Ctilde₂ < 1 ∧
        ∀ n, Ctilde₁ ≤ (cayleyAt ξ (z n)).re / (cayleyAt ξ (z (n + 1))).re ∧
          (cayleyAt ξ (z n)).re / (cayleyAt ξ (z (n + 1))).re ≤ Ctilde₂)

/-- Explicit propositional formula for `IsFineZeroSeq`. -/
theorem isFineZeroSeq_def (z : ℕ → ℂ) :
    IsFineZeroSeq z =
      ∃ (ξ : ℂ) (θ T₁ T₂ : ℝ),
        ‖ξ‖ = 1 ∧ θ ∈ Set.Ioo 0 Real.pi ∧ T₁ ≠ 0 ∧ T₂ ≠ 0 ∧
          (∀ n, z n ∈ stripCone ξ θ T₁ T₂) ∧
          Antitone (fun n ↦ ‖ξ - z n‖) ∧
          Tendsto (fun n ↦ ‖ξ - z n‖) atTop (𝓝 0) ∧
          (∃ ε δ : ℝ, 0 < ε ∧ ε ≤ δ ∧ δ < 1 ∧
            ∀ n, ε ≤ TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ∧
              TauCeti.pseudoHyperbolicExpr (z n) (z (n + 1)) ≤ δ) ∧
          (∃ (N : ℕ) (C₁ C₂ : ℝ), 0 < C₁ ∧ C₁ ≤ C₂ ∧ C₂ < 1 ∧
            ∀ n ≥ N, C₁ ≤ ‖(ξ - z (n + 1)) / (ξ - z n)‖ ∧
              ‖(ξ - z (n + 1)) / (ξ - z n)‖ ≤ C₂) ∧
          Summable (fun n ↦ ‖ξ - z n‖) ∧
          StrictMono (fun n ↦ (cayleyAt ξ (z n)).re) ∧
          Tendsto (fun n ↦ (cayleyAt ξ (z n)).re) atTop atTop ∧
          (∃ Ctilde₁ Ctilde₂ : ℝ, 0 < Ctilde₁ ∧ Ctilde₁ ≤ Ctilde₂ ∧ Ctilde₂ < 1 ∧
            ∀ n, Ctilde₁ ≤ (cayleyAt ξ (z n)).re / (cayleyAt ξ (z (n + 1))).re ∧
              (cayleyAt ξ (z n)).re / (cayleyAt ξ (z (n + 1))).re ≤ Ctilde₂) := rfl

/-- Every fine zero sequence is a strip-cone zero sequence (`IsStripConeZeroSeq`). -/
theorem IsFineZeroSeq.isStripConeZeroSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    IsStripConeZeroSeq z := by
  rcases hz with ⟨ξ, θ, T₁, T₂, hξ, hθ, hT₁, hT₂, hmem, hanti, htend,
    ⟨ε, δ, hε, hεδ, hδ, hρ⟩, _, _, _, _, _⟩
  exact ⟨ξ, θ, T₁, T₂, hξ, hθ, hT₁, hT₂, hmem, hanti, htend,
    δ, ⟨hε.trans_le hεδ, hδ⟩, fun n ↦ (hρ n).2⟩

/-- Every fine zero sequence satisfies the Blaschke condition $\sum_n (1 - |z_n|) < \infty$. -/
theorem IsFineZeroSeq.isBlaschkeSeq {z : ℕ → ℂ} (hz : IsFineZeroSeq z) :
    Complex.IsBlaschkeSeq z := by
  rcases hz with ⟨ξ, θ, T₁, T₂, hξ, _, _, _, hmem, _, _, _, _, hsum, _, _, _⟩
  refine ⟨fun n ↦ (hmem n).1, hsum.of_nonneg_of_le
    (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hmem n).1).le)
    (fun n ↦ by have htri := norm_sub_norm_le ξ (z n); rwa [hξ] at htri)⟩

/-- Membership in the fine strip-cone Blaschke product class $\widetilde{\mathcal{H}}_{SC}
\subseteq \mathcal{H}_{SC}$. -/
def MemFineStripConeClass (B : InnerFunctionSpace) : Prop :=
  ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z

/-- Explicit propositional formula for `MemFineStripConeClass`. -/
theorem memFineStripConeClass_def (B : InnerFunctionSpace) :
    MemFineStripConeClass B =
      ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z := rfl

/-- Definitional characterization of `MemFineStripConeClass`. -/
@[simp, grind =]
theorem memFineStripConeClass_iff {B : InnerFunctionSpace} :
    MemFineStripConeClass B ↔
      ∃ z : ℕ → ℂ, IsBlaschkeProductWithZeros B z ∧ IsFineZeroSeq z := Iff.rfl

/-- Inclusion $\widetilde{\mathcal{H}}_{SC} \subseteq \mathcal{H}_{SC}$. -/
theorem MemFineStripConeClass.memStripConeBlaschkeClass {B : InnerFunctionSpace}
    (hB : MemFineStripConeClass B) : MemStripConeBlaschkeClass B :=
  let ⟨z, hBz, hfine⟩ := hB; ⟨z, hBz, hfine.isStripConeZeroSeq⟩

/-- Explicit non-degenerate fine zero sequence $z_n = 1 - 2^{-(n+1)} \in (0, 1) \subset B(0, 1)$
lying on the horizontal diameter inside $SC(1, \frac{\pi}{2}, -1, 1)$. -/
noncomputable def exampleFineZeroSeq (n : ℕ) : ℂ := ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ)

/-- Pointwise evaluation of `exampleFineZeroSeq`. -/
@[simp, grind =]
theorem exampleFineZeroSeq_apply (n : ℕ) :
    exampleFineZeroSeq n = ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) := rfl

private lemma exampleFineZeroSeq_ne_zero (n : ℕ) : exampleFineZeroSeq n ≠ 0 := by
  have hlt : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [exampleFineZeroSeq_apply]; exact Complex.ofReal_ne_zero.mpr (by linarith)

private lemma norm_one_sub_exampleFineZeroSeq (n : ℕ) :
    ‖(1 : ℂ) - exampleFineZeroSeq n‖ = (1 / 2 : ℝ) ^ (n + 1) := by
  have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  rw [exampleFineZeroSeq_apply, show (1 : ℂ) - ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) =
    (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; ring, Complex.norm_of_nonneg hpos.le]

private lemma re_cayley_exampleFineZeroSeq (n : ℕ) :
    (cayleyAt 1 (exampleFineZeroSeq n)).re = (2 : ℝ) ^ (n + 2) - 1 := by
  have hp : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have hne : (1 / 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  rw [cayleyAt_apply, exampleFineZeroSeq_apply,
    show (1 : ℂ) + ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) =
      ((2 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) - ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_div, Complex.ofReal_re, div_eq_iff hne]
  linear_combination -2 * hp + (1 / 2 : ℝ) ^ (n + 1) * pow_succ' (2 : ℝ) (n + 1)

/-- `exampleFineZeroSeq` is a genuine fine zero sequence in $SC(1, \frac{\pi}{2}, -1, 1)$. -/
theorem isFineZeroSeq_exampleFineZeroSeq : IsFineZeroSeq exampleFineZeroSeq := by
  refine ⟨1, Real.pi / 2, -1, 1, norm_one, ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩,
    by norm_num, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hp_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hp_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.succ_le_succ (Nat.zero_le n))
    refine ⟨by rw [mem_ball_zero_iff, exampleFineZeroSeq_apply,
      Complex.norm_of_nonneg (by linarith)]; linarith, ?_⟩
    have hquot : 2 * (1 : ℂ) / (1 - exampleFineZeroSeq n) = ((2 ^ (n + 2) : ℝ) : ℂ) := by
      rw [exampleFineZeroSeq_apply, mul_one,
        show (1 : ℂ) - ((1 - (1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) =
          (((1 / 2 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div]
      congr 1; rw [one_div, inv_pow, div_inv_eq_mul, pow_succ' (2 : ℝ) (n + 1)]
    rw [hquot, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  · intro m n hmn
    change ‖(1 : ℂ) - exampleFineZeroSeq n‖ ≤ ‖(1 : ℂ) - exampleFineZeroSeq m‖
    rw [norm_one_sub_exampleFineZeroSeq, norm_one_sub_exampleFineZeroSeq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hmn)
  · simp_rw [norm_one_sub_exampleFineZeroSeq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  · refine ⟨1 / 3, 2 / 5, by norm_num, by norm_num, by norm_num, fun n ↦ ?_⟩
    set r : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le : r ≤ 1 / 2 := by
      simpa [r] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (Nat.succ_le_succ (Nat.zero_le n))
    have hsucc : exampleFineZeroSeq (n + 1) = ((1 - r / 2 : ℝ) : ℂ) := by
      dsimp only [exampleFineZeroSeq, r]; rw [pow_succ]; push_cast; ring
    have hρ : TauCeti.pseudoHyperbolicExpr (exampleFineZeroSeq n) (exampleFineZeroSeq (n + 1)) =
        1 / (3 - r) := by
      rw [TauCeti.pseudoHyperbolicExpr_def, show exampleFineZeroSeq n = ((1 - r : ℝ) : ℂ) from rfl,
        hsucc, Complex.conj_ofReal,
        show ((1 - r : ℝ) : ℂ) - ((1 - r / 2 : ℝ) : ℂ) = ((-(r / 2) : ℝ) : ℂ) by push_cast; ring,
        show (1 : ℂ) - ((1 - r / 2 : ℝ) : ℂ) * ((1 - r : ℝ) : ℂ) =
          (((r / 2) * (3 - r) : ℝ) : ℂ) by push_cast; ring,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr_pos),
        Complex.norm_of_nonneg (by nlinarith)]
      field_simp [hr_pos.ne', (show (0 : ℝ) < 3 - r by linarith).ne']
    rw [hρ]
    exact ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
  · refine ⟨0, 1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, fun n _ ↦ ?_⟩
    rw [norm_div, norm_one_sub_exampleFineZeroSeq, norm_one_sub_exampleFineZeroSeq,
      pow_succ, mul_div_cancel_left₀ _ (by positivity)]
    exact ⟨le_rfl, le_rfl⟩
  · simp_rw [norm_one_sub_exampleFineZeroSeq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  · simp_rw [re_cayley_exampleFineZeroSeq]
    exact fun m n hmn ↦ by
      linarith [pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (by omega : m + 2 < n + 2)]
  · simp_rw [re_cayley_exampleFineZeroSeq]
    exact tendsto_atTop_add_const_right atTop (-1)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2))
  · simp_rw [re_cayley_exampleFineZeroSeq]
    refine ⟨3 / 7, 1 / 2, by norm_num, by norm_num, by norm_num, fun n ↦ ?_⟩
    set P : ℝ := (2 : ℝ) ^ (n + 2)
    have hP_ge : 4 ≤ P :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ one_le_two (by omega))
    rw [show (2 : ℝ) ^ (n + 1 + 2) = 2 * P by dsimp only [P]; rw [pow_succ']]
    exact ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
      (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

/-- `exampleFineZeroSeq` is a strip-cone zero sequence. -/
theorem isStripConeZeroSeq_exampleFineZeroSeq : IsStripConeZeroSeq exampleFineZeroSeq :=
  isFineZeroSeq_exampleFineZeroSeq.isStripConeZeroSeq

/-- Concrete non-degenerate infinite Blaschke product in $\widetilde{\mathcal{H}}_{SC} \subseteq
\mathcal{H}_{SC}$ with zero sequence $z_n = 1 - 2^{-(n+1)}$. -/
noncomputable def exampleStripConeBlaschke : InnerFunctionSpace :=
  blaschkeInner 1 isFineZeroSeq_exampleFineZeroSeq.isBlaschkeSeq

/-- `exampleStripConeBlaschke` belongs to the fine Blaschke class $\widetilde{\mathcal{H}}_{SC}$. -/
theorem memFineStripConeClass_exampleStripConeBlaschke :
    MemFineStripConeClass exampleStripConeBlaschke :=
  ⟨exampleFineZeroSeq,
    isBlaschkeProductWithZeros_blaschkeInner 1 isFineZeroSeq_exampleFineZeroSeq.isBlaschkeSeq
      exampleFineZeroSeq_ne_zero,
    isFineZeroSeq_exampleFineZeroSeq⟩

/-- `exampleStripConeBlaschke` belongs to the strip-cone Blaschke class $\mathcal{H}_{SC}$. -/
theorem memStripConeBlaschkeClass_exampleStripConeBlaschke :
    MemStripConeBlaschkeClass exampleStripConeBlaschke :=
  memFineStripConeClass_exampleStripConeBlaschke.memStripConeBlaschkeClass

end Papers.arxiv_2302_00830
