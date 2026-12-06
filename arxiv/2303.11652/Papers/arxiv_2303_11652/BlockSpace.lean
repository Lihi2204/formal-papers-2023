module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652 (v1),
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.CentralBlock
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Punctured Central Block Spaces, Hölder's Inequality, and Zorko–Morrey Duality

This module completes the formalization of Section 2.2 and the duality bridge of Section 2.3 of
`arXiv:2303.11652v1` under standard Lean axioms, re-exporting `CentralBlock` so downstream
modules importing `Papers.arxiv_2303_11652.BlockSpace` receive the full block-space API:

* the punctured central block Banach space $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ and its
  canonical linear isometric equivalence
  $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p) \simeq_{\mathrm{li}}
  \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$;
* Lemma 2.1 (Hölder's inequality for $M_{r,\alpha}(\mathbb{Q}_p)$ and
  $\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$, together with its punctured counterpart);
* the continuous bilinear integral pairing and injective norm-contractive duality maps realizing
  Eq. (2.2):
  $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p) \overset{\ast}{\longrightarrow}
  \mathfrak{B}_{r',\alpha}(\mathbb{Q}_p) \overset{\ast}{\longrightarrow}
  M_{r,\alpha}(\mathbb{Q}_p)$.

## Main declarations

* `Papers.arxiv_2303_11652.IsPuncturedCentralBlock`,
  `Papers.arxiv_2303_11652.PuncturedCentralBlockSpace`,
  `Papers.arxiv_2303_11652.centralBlockLinearIsometryEquivPunctured`:
  punctured central $(r, \alpha)$-blocks, Banach space structure on
  $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$, compact local $L^r$ integrability on
  $\mathbb{Q}_p^*$, and isometric equivalence with $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$.
* `Papers.arxiv_2303_11652.lintegral_enorm_mul_le_eCentralMorreyNorm_mul_eCentralBlockNorm`,
  `Papers.arxiv_2303_11652.integrable_mul_of_memCentralMorrey_memCentralBlock`,
  `Papers.arxiv_2303_11652.holder_inequality_centralMorrey_centralBlock`:
  Hölder's inequality for $M_{r,\alpha}(\mathbb{Q}_p)$ and $\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$.
* `Papers.arxiv_2303_11652.morreyBlockPairing`,
  `Papers.arxiv_2303_11652.centralMorreyToBlockDual`,
  `Papers.arxiv_2303_11652.injective_centralMorreyToBlockDual`,
  `Papers.arxiv_2303_11652.centralBlockToZorkoDual`,
  `Papers.arxiv_2303_11652.injective_centralBlockToZorkoDual`:
  continuous bilinear pairing and injective norm-contractive duality embeddings into
  $(\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p))^*$ and $(\widetilde{M}_{r,\alpha}(\mathbb{Q}_p))^*$.

## Source correspondence

* `main.tex` (Sections 2.2--2.3, lines 237--304):
  - Punctured block space equivalence (Definition 2.3):
    `IsPuncturedCentralBlock`, `PuncturedCentralBlockSpace`,
    `centralBlockLinearIsometryEquivPunctured`.
  - Hölder's inequality (Lemma 2.1, lines 267--273):
    `lintegral_enorm_mul_le_eCentralMorreyNorm_mul_eCentralBlockNorm`,
    `integrable_mul_of_memCentralMorrey_memCentralBlock`,
    `integral_norm_mul_le_centralMorreyNorm_mul_centralBlockNorm`,
    `holder_inequality_centralMorrey_centralBlock`.
  - Duality chain (Eq. (2.2), line 299):
    `morreyBlockPairing`, `centralMorreyToBlockDual`, `injective_centralMorreyToBlockDual`,
    `centralBlockToZorkoDual`, `injective_centralBlockToZorkoDual`.

## Formalization Notes

See `Papers/arxiv_2303_11652/CentralBlock.lean` for the origin singularity counterexample on
Definition 2.3 and `Papers/arxiv_2303_11652/MorreySpaces.lean` for Section 2.3.
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos' (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real' (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma padicHaar_centralBall_ne_zero' (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top' (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma padicHaar_centralBall_rpow_ne_zero' (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ 0 := by
  intro h0
  rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero' p k h1
  · exact padicHaar_centralBall_ne_top' p k h1

private lemma padicHaar_centralBall_rpow_ne_top' (p : ℕ) [Fact p.Prime] (α : ℝ) (k : ℤ) :
    (padicHaar p (centralBall p k)) ^ α ≠ ⊤ := by
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact padicHaar_centralBall_ne_zero' p k h1
  · exact padicHaar_centralBall_ne_top' p k h1

private lemma nat_rpow_zpow_eq_ofReal' (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [← Real.rpow_intCast (p : ℝ) k,
    ← ENNReal.ofReal_rpow_of_pos (prime_pos' p), ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

private lemma exists_mem_annulus_of_ne_zero (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx0 : x ≠ 0) :
    ∃ N : ℕ, x ∈ centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)) := by
  obtain ⟨k₁, hxk₁⟩ := mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x))
  have hnot : x ∉ ⋂ k : ℤ, centralBall p k := by rw [iInter_centralBall]; simpa using hx0
  obtain ⟨k₂, hxk₂⟩ := by simpa only [mem_iInter, not_forall] using hnot
  set N : ℕ := max k₁.natAbs k₂.natAbs
  have hNk₂ : -(N : ℤ) ≤ k₂ := by
    have : -k₂ ≤ k₂.natAbs := by omega
    omega
  exact ⟨N, centralBall_mono p (Int.le_natAbs.trans (by omega)) hxk₁,
    fun hxm ↦ hxk₂ (centralBall_mono p hNk₂ hxm)⟩

/-! ### Punctured Central Block Space $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ -/

section PuncturedBlock

variable (p : ℕ) [Fact p.Prime]

/-- Pushforward of `puncturedHaar p` along `Subtype.val : ℚ_p^* → ℚ_p` equals `padicHaar p`. -/
@[simp, grind =]
theorem map_puncturedPadicVal_puncturedHaar :
    (puncturedHaar p).map (Subtype.val : PuncturedPadic p → ℚ_[p]) = padicHaar p := by
  ext E hE
  rw [Measure.map_apply (measurableEmbedding_puncturedPadicVal p).measurable hE,
    puncturedHaar_def, (measurableEmbedding_puncturedPadicVal p).comap_apply]
  have heq : (Subtype.val : PuncturedPadic p → ℚ_[p]) '' (Subtype.val ⁻¹' E) = E \ {0} := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hE', hxy⟩ ↦ ⟨hxy ▸ hE', hxy ▸ hx⟩, fun ⟨hyE, hy0⟩ ↦ ⟨y, hy0, hyE, rfl⟩⟩
  rw [heq, MeasureTheory.measure_sdiff_null (padicHaar_singleton p 0)]

/-- Inclusion `Subtype.val : ℚ_p^* → ℚ_p` is measure-preserving between `puncturedHaar p` and
`padicHaar p`. -/
theorem measurePreserving_puncturedPadicVal :
    MeasurePreserving (Subtype.val : PuncturedPadic p → ℚ_[p]) (puncturedHaar p) (padicHaar p) :=
  ⟨(measurableEmbedding_puncturedPadicVal p).measurable, map_puncturedPadicVal_puncturedHaar p⟩

/-- Equivalence of almost-everywhere predicates on $\mathbb{Q}_p^*$ and $\mathbb{Q}_p$. -/
theorem ae_puncturedHaar_iff {P : ℚ_[p] → Prop} :
    (∀ᵐ x ∂(puncturedHaar p), P x.1) ↔ ∀ᵐ y ∂(padicHaar p), P y := by
  simp only [ae_iff, puncturedHaar_def, (measurableEmbedding_puncturedPadicVal p).comap_apply]
  have himg : (Subtype.val : PuncturedPadic p → ℚ_[p]) '' {x | ¬ P x.1} = {y | ¬ P y} \ {0} := by
    ext y
    simp only [mem_image, Subtype.exists, Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨x, hx0, hPx, hxy⟩ ↦ ⟨hxy ▸ hPx, hxy ▸ hx0⟩, fun ⟨hPy, hy0⟩ ↦ ⟨y, hy0, hPy, rfl⟩⟩
  rw [himg, MeasureTheory.measure_sdiff_null (padicHaar_singleton p 0)]

/-- Dependent almost-everywhere transfer between `PuncturedPadic p` and `ℚ_[p]`. -/
theorem ae_puncturedHaar_iff' {Q : PuncturedPadic p → Prop} :
    (∀ᵐ x ∂(puncturedHaar p), Q x) ↔ ∀ᵐ y ∂(padicHaar p), ∀ hy : y ≠ 0, Q ⟨y, hy⟩ := by
  rw [← ae_puncturedHaar_iff p (P := fun y ↦ ∀ hy : y ≠ 0, Q ⟨y, hy⟩)]
  exact ⟨fun h ↦ h.mono fun _ hx _ ↦ hx, fun h ↦ h.mono fun x hx ↦ hx x.2⟩

/-- Punctured central ball $B^n \setminus \{0\} \subseteq \mathbb{Q}_p^*$. -/
@[expose]
noncomputable def puncturedCentralBall (n : ℤ) : Set (PuncturedPadic p) :=
  (Subtype.val : PuncturedPadic p → ℚ_[p]) ⁻¹' centralBall p n

theorem puncturedCentralBall_def (n : ℤ) :
    puncturedCentralBall p n = (Subtype.val : PuncturedPadic p → ℚ_[p]) ⁻¹' centralBall p n := rfl

@[simp, grind =]
theorem puncturedHaar_puncturedCentralBall (n : ℤ) :
    puncturedHaar p (puncturedCentralBall p n) = padicHaar p (centralBall p n) := by
  rw [← map_puncturedPadicVal_puncturedHaar p,
    Measure.map_apply (measurableEmbedding_puncturedPadicVal p).measurable
      (measurableSet_centralBall p n), puncturedCentralBall_def]

/-- Restriction of $f : \mathbb{Q}_p \to \mathbb{C}$ to $\mathbb{Q}_p^*$. -/
@[expose]
def restrictPunctured (f : ℚ_[p] → ℂ) : PuncturedPadic p → ℂ := fun x ↦ f x.1

/-- Extension by zero of $g : \mathbb{Q}_p^* \to \mathbb{C}$ to $\mathbb{Q}_p$. -/
@[expose]
noncomputable def extendPuncturedZero (g : PuncturedPadic p → ℂ) : ℚ_[p] → ℂ :=
  Function.extend (Subtype.val : PuncturedPadic p → ℚ_[p]) g 0

@[simp, grind =] theorem restrictPunctured_apply (f : ℚ_[p] → ℂ) (x : PuncturedPadic p) :
    restrictPunctured p f x = f x.1 := rfl

@[simp, grind =] theorem extendPuncturedZero_zero_arg (g : PuncturedPadic p → ℂ) :
    extendPuncturedZero p g 0 = 0 :=
  Function.extend_apply' g (0 : ℚ_[p] → ℂ) (0 : ℚ_[p]) fun ⟨x, hx⟩ ↦ x.2 hx

@[simp, grind =] theorem extendPuncturedZero_coe (g : PuncturedPadic p → ℂ)
    (x : PuncturedPadic p) : extendPuncturedZero p g x.1 = g x :=
  Subtype.val_injective.extend_apply g 0 x

@[simp, grind =] theorem restrictPunctured_extendPuncturedZero (g : PuncturedPadic p → ℂ) :
    restrictPunctured p (extendPuncturedZero p g) = g :=
  funext fun x ↦ extendPuncturedZero_coe p g x

@[simp] theorem extendPuncturedZero_zero :
    extendPuncturedZero p (0 : PuncturedPadic p → ℂ) = 0 := by
  ext y
  by_cases hy : y = 0
  · subst hy; simp
  · exact (extendPuncturedZero_coe p 0 ⟨y, hy⟩).trans rfl

theorem extendPuncturedZero_add (g₁ g₂ : PuncturedPadic p → ℂ) :
    extendPuncturedZero p (g₁ + g₂) = extendPuncturedZero p g₁ + extendPuncturedZero p g₂ := by
  ext y
  by_cases hy : y = 0
  · subst hy; simp
  · rw [Pi.add_apply]
    exact (extendPuncturedZero_coe p (g₁ + g₂) ⟨y, hy⟩).trans <|
      (Pi.add_apply g₁ g₂ ⟨y, hy⟩).trans <|
        congrArg₂ (· + ·) (extendPuncturedZero_coe p g₁ ⟨y, hy⟩).symm
          (extendPuncturedZero_coe p g₂ ⟨y, hy⟩).symm

theorem extendPuncturedZero_smul {𝕜 : Type*} [SMulZeroClass 𝕜 ℂ] (c : 𝕜)
    (g : PuncturedPadic p → ℂ) :
    extendPuncturedZero p (c • g) = c • extendPuncturedZero p g := by
  ext y
  by_cases hy : y = 0
  · subst hy; simp
  · rw [Pi.smul_apply]
    exact (extendPuncturedZero_coe p (c • g) ⟨y, hy⟩).trans <|
      (Pi.smul_apply c g ⟨y, hy⟩).trans <|
        congrArg (c • ·) (extendPuncturedZero_coe p g ⟨y, hy⟩).symm

theorem extendPuncturedZero_restrictPunctured_ae (f : ℚ_[p] → ℂ) :
    extendPuncturedZero p (restrictPunctured p f) =ᵐ[padicHaar p] f := by
  filter_upwards [padicHaar_compl_zero_ae p] with x hx
  exact extendPuncturedZero_coe p (restrictPunctured p f) ⟨x, by simpa using hx⟩

theorem aestronglyMeasurable_restrictPunctured_iff {f : ℚ_[p] → ℂ} :
    AEStronglyMeasurable (restrictPunctured p f) (puncturedHaar p) ↔
      AEStronglyMeasurable f (padicHaar p) :=
  (measurePreserving_puncturedPadicVal p).aestronglyMeasurable_comp_iff
    (measurableEmbedding_puncturedPadicVal p)

theorem aestronglyMeasurable_extendPuncturedZero_iff {g : PuncturedPadic p → ℂ} :
    AEStronglyMeasurable (extendPuncturedZero p g) (padicHaar p) ↔
      AEStronglyMeasurable g (puncturedHaar p) := by
  rw [← aestronglyMeasurable_restrictPunctured_iff p, restrictPunctured_extendPuncturedZero]

@[simp, grind =]
theorem eLpNorm_restrictPunctured (f : ℚ_[p] → ℂ) (q : ℝ≥0∞) :
    eLpNorm (restrictPunctured p f) q (puncturedHaar p) = eLpNorm f q (padicHaar p) := by
  by_cases hf : AEStronglyMeasurable f (padicHaar p)
  · exact eLpNorm_comp_measurePreserving hf (measurePreserving_puncturedPadicVal p)
  · have hf' : ¬ AEStronglyMeasurable (restrictPunctured p f) (puncturedHaar p) :=
      mt (aestronglyMeasurable_restrictPunctured_iff p).mp hf
    rw [eLpNorm_of_not_aestronglyMeasurable hf', eLpNorm_of_not_aestronglyMeasurable hf]

@[simp, grind =]
theorem eLpNorm_extendPuncturedZero (g : PuncturedPadic p → ℂ) (q : ℝ≥0∞) :
    eLpNorm (extendPuncturedZero p g) q (padicHaar p) = eLpNorm g q (puncturedHaar p) := by
  rw [← eLpNorm_restrictPunctured p, restrictPunctured_extendPuncturedZero]

/-- Central $(r, \alpha)$-block predicate on the punctured space $\mathbb{Q}_p^*$. -/
@[expose]
def IsPuncturedCentralBlock (r α : ℝ) (a : PuncturedPadic p → ℂ) : Prop :=
  AEStronglyMeasurable a (puncturedHaar p) ∧
    ∃ n : ℤ, Function.support a ⊆ puncturedCentralBall p n ∧
      eLpNorm a (ENNReal.ofReal r) (puncturedHaar p) ≤
        (puncturedHaar p (puncturedCentralBall p n)) ^ (-α)

theorem isPuncturedCentralBlock_def (r α : ℝ) (a : PuncturedPadic p → ℂ) :
    IsPuncturedCentralBlock p r α a = (AEStronglyMeasurable a (puncturedHaar p) ∧
      ∃ n : ℤ, Function.support a ⊆ puncturedCentralBall p n ∧
        eLpNorm a (ENNReal.ofReal r) (puncturedHaar p) ≤
          (puncturedHaar p (puncturedCentralBall p n)) ^ (-α)) := rfl

@[simp, grind =] theorem isPuncturedCentralBlock_iff {r α : ℝ} {a : PuncturedPadic p → ℂ} :
    IsPuncturedCentralBlock p r α a ↔ AEStronglyMeasurable a (puncturedHaar p) ∧
      ∃ n : ℤ, Function.support a ⊆ puncturedCentralBall p n ∧
        eLpNorm a (ENNReal.ofReal r) (puncturedHaar p) ≤
          (puncturedHaar p (puncturedCentralBall p n)) ^ (-α) := Iff.rfl

/-- Punctured central $(r, \alpha)$-block decomposition on $\mathbb{Q}_p^*$. -/
@[expose]
def IsPuncturedCentralBlockDecomp (r α : ℝ) (g : PuncturedPadic p → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → PuncturedPadic p → ℂ) : Prop :=
  Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsPuncturedCentralBlock p r α (a k)) ∧
    ∀ᵐ x ∂(puncturedHaar p), HasSum (fun k ↦ lam k • a k x) (g x)

theorem isPuncturedCentralBlockDecomp_def (r α : ℝ) (g : PuncturedPadic p → ℂ)
    (lam : ℕ → ℂ) (a : ℕ → PuncturedPadic p → ℂ) :
    IsPuncturedCentralBlockDecomp p r α g lam a =
      (Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsPuncturedCentralBlock p r α (a k)) ∧
        ∀ᵐ x ∂(puncturedHaar p), HasSum (fun k ↦ lam k • a k x) (g x)) := rfl

@[simp, grind =] theorem isPuncturedCentralBlockDecomp_iff {r α : ℝ} {g : PuncturedPadic p → ℂ}
    {lam : ℕ → ℂ} {a : ℕ → PuncturedPadic p → ℂ} :
    IsPuncturedCentralBlockDecomp p r α g lam a ↔
      Summable (fun k ↦ ‖lam k‖) ∧ (∀ k, IsPuncturedCentralBlock p r α (a k)) ∧
        ∀ᵐ x ∂(puncturedHaar p), HasSum (fun k ↦ lam k • a k x) (g x) := Iff.rfl

/-- Extended central block seminorm on $\mathbb{Q}_p^*$. -/
@[expose]
noncomputable def ePuncturedCentralBlockNorm (r α : ℝ) (g : PuncturedPadic p → ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℂ) (a : ℕ → PuncturedPadic p → ℂ) (_ : IsPuncturedCentralBlockDecomp p r α g lam a),
    ∑' k : ℕ, ‖lam k‖ₑ

theorem ePuncturedCentralBlockNorm_def (r α : ℝ) (g : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α g =
      ⨅ (lam : ℕ → ℂ) (a : ℕ → PuncturedPadic p → ℂ)
        (_ : IsPuncturedCentralBlockDecomp p r α g lam a), ∑' k : ℕ, ‖lam k‖ₑ := rfl

/-- Membership predicate for $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
@[expose]
def MemPuncturedCentralBlock (r α : ℝ) (g : PuncturedPadic p → ℂ) : Prop :=
  AEStronglyMeasurable g (puncturedHaar p) ∧ ePuncturedCentralBlockNorm p r α g < ⊤

theorem memPuncturedCentralBlock_def (r α : ℝ) (g : PuncturedPadic p → ℂ) :
    MemPuncturedCentralBlock p r α g =
      (AEStronglyMeasurable g (puncturedHaar p) ∧ ePuncturedCentralBlockNorm p r α g < ⊤) := rfl

@[simp, grind =] theorem memPuncturedCentralBlock_iff {r α : ℝ} {g : PuncturedPadic p → ℂ} :
    MemPuncturedCentralBlock p r α g ↔
      AEStronglyMeasurable g (puncturedHaar p) ∧ ePuncturedCentralBlockNorm p r α g < ⊤ := Iff.rfl

/-- Real-valued block norm on $\mathbb{Q}_p^*$. -/
@[expose]
noncomputable def puncturedCentralBlockNorm (r α : ℝ) (g : PuncturedPadic p → ℂ) : ℝ :=
  (ePuncturedCentralBlockNorm p r α g).toReal

theorem puncturedCentralBlockNorm_def (r α : ℝ) (g : PuncturedPadic p → ℂ) :
    puncturedCentralBlockNorm p r α g = (ePuncturedCentralBlockNorm p r α g).toReal := rfl

theorem IsCentralBlock.restrictPunctured {r α : ℝ} {b : ℚ_[p] → ℂ}
    (hb : IsCentralBlock p r α b) : IsPuncturedCentralBlock p r α (restrictPunctured p b) := by
  rcases hb with ⟨hmeas, n, hsupp, hnorm⟩
  exact ⟨(aestronglyMeasurable_restrictPunctured_iff p).mpr hmeas, n,
    fun _ hx ↦ hsupp (by simpa [Function.mem_support] using hx),
    by simpa [eLpNorm_restrictPunctured, puncturedHaar_puncturedCentralBall] using hnorm⟩

@[grind =] theorem isCentralBlock_extendPuncturedZero_iff {r α : ℝ}
    {a : PuncturedPadic p → ℂ} :
    IsCentralBlock p r α (extendPuncturedZero p a) ↔ IsPuncturedCentralBlock p r α a := by
  refine ⟨fun h ↦ by simpa using h.restrictPunctured p, fun ⟨hmeas, n, hsupp, hnorm⟩ ↦ ?_⟩
  refine ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr hmeas, n, fun y hy ↦ ?_,
    by simpa [eLpNorm_extendPuncturedZero, puncturedHaar_puncturedCentralBall] using hnorm⟩
  rw [Function.mem_support] at hy
  by_cases hy0 : y = 0
  · exact (hy (by simp [hy0])).elim
  · exact hsupp (Function.mem_support.mpr
      (by simpa [extendPuncturedZero_coe p a ⟨y, hy0⟩] using hy))

/-- Restricting $f : \mathbb{Q}_p \to \mathbb{C}$ to $\mathbb{Q}_p^*$ preserves the extended
central block norm. -/
@[simp, grind =] theorem ePuncturedCentralBlockNorm_restrictPunctured (r α : ℝ) (f : ℚ_[p] → ℂ) :
    ePuncturedCentralBlockNorm p r α (restrictPunctured p f) = eCentralBlockNorm p r α f := by
  refine le_antisymm ?_ ?_
  · rw [eCentralBlockNorm_def]
    refine le_iInf fun lam ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    exact iInf_le_of_le lam (iInf_le_of_le (fun k ↦ restrictPunctured p (a k)) (iInf_le _
      ⟨hdec.1, fun k ↦ (hdec.2.1 k).restrictPunctured p, (ae_puncturedHaar_iff p).mpr hdec.2.2⟩))
  · rw [ePuncturedCentralBlockNorm_def]
    refine le_iInf fun lam ↦ le_iInf fun a ↦ le_iInf fun hpdec ↦ ?_
    refine eCentralBlockNorm_le_of_isCentralBlockDecomp p
      ⟨hpdec.1, fun k ↦ (isCentralBlock_extendPuncturedZero_iff p).mpr (hpdec.2.1 k), ?_⟩
    filter_upwards [(ae_puncturedHaar_iff' p).mp hpdec.2.2, padicHaar_compl_zero_ae p] with y hy hy0
    have hy0' : y ≠ 0 := by simpa using hy0
    simpa only [extendPuncturedZero_coe p _ ⟨y, hy0'⟩, restrictPunctured_apply] using hy hy0'

/-- Extending $g : \mathbb{Q}_p^* \to \mathbb{C}$ by zero preserves the extended central block
norm. -/
@[simp, grind =] theorem eCentralBlockNorm_extendPuncturedZero (r α : ℝ)
    (g : PuncturedPadic p → ℂ) :
    eCentralBlockNorm p r α (extendPuncturedZero p g) = ePuncturedCentralBlockNorm p r α g := by
  rw [← ePuncturedCentralBlockNorm_restrictPunctured p, restrictPunctured_extendPuncturedZero]

theorem ePuncturedCentralBlockNorm_congr_ae {r α : ℝ} {g₁ g₂ : PuncturedPadic p → ℂ}
    (h : g₁ =ᵐ[puncturedHaar p] g₂) :
    ePuncturedCentralBlockNorm p r α g₁ = ePuncturedCentralBlockNorm p r α g₂ := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α g₁,
    ← eCentralBlockNorm_extendPuncturedZero p r α g₂]
  refine eCentralBlockNorm_congr_ae p ?_
  filter_upwards [(ae_puncturedHaar_iff' p).mp h, padicHaar_compl_zero_ae p] with y hy hy0
  have hy0' : y ≠ 0 := by simpa using hy0
  simpa only [extendPuncturedZero_coe p _ ⟨y, hy0'⟩] using hy hy0'

@[simp, grind =] theorem ePuncturedCentralBlockNorm_zero (r α : ℝ) :
    ePuncturedCentralBlockNorm p r α (0 : PuncturedPadic p → ℂ) = 0 := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α, extendPuncturedZero_zero,
    eCentralBlockNorm_zero]

theorem ePuncturedCentralBlockNorm_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ]
    [IsBoundedSMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (g : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α (c • g) ≤ ‖c‖ₑ * ePuncturedCentralBlockNorm p r α g := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α (c • g),
    ← eCentralBlockNorm_extendPuncturedZero p r α g, extendPuncturedZero_smul]
  exact eCentralBlockNorm_smul_le p r α c _

theorem ePuncturedCentralBlockNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 ℂ]
    [NormSMulClass 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (g : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α (c • g) = ‖c‖ₑ * ePuncturedCentralBlockNorm p r α g := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α (c • g),
    ← eCentralBlockNorm_extendPuncturedZero p r α g, extendPuncturedZero_smul]
  exact eCentralBlockNorm_smul p r α c _

@[simp, grind =] theorem ePuncturedCentralBlockNorm_neg (r α : ℝ) (g : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α (-g) = ePuncturedCentralBlockNorm p r α g := by
  rw [← neg_one_smul ℂ g, ePuncturedCentralBlockNorm_smul, eNorm_neg, eNorm_one, one_mul]

theorem ePuncturedCentralBlockNorm_add_le (r α : ℝ) (g₁ g₂ : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α (g₁ + g₂) ≤
      ePuncturedCentralBlockNorm p r α g₁ + ePuncturedCentralBlockNorm p r α g₂ := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α (g₁ + g₂),
    ← eCentralBlockNorm_extendPuncturedZero p r α g₁,
    ← eCentralBlockNorm_extendPuncturedZero p r α g₂, extendPuncturedZero_add]
  exact eCentralBlockNorm_add_le p r α _ _

theorem ePuncturedCentralBlockNorm_eq_zero_iff {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {g : PuncturedPadic p → ℂ} :
    ePuncturedCentralBlockNorm p r α g = 0 ↔ g =ᵐ[puncturedHaar p] 0 := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α g, eCentralBlockNorm_eq_zero_iff p hr hα]
  refine ⟨fun h ↦ ((ae_puncturedHaar_iff p (P := fun y ↦
      extendPuncturedZero p g y = 0)).mpr h).mono fun x hx ↦ by simpa using hx, fun h ↦ ?_⟩
  filter_upwards [(ae_puncturedHaar_iff' p).mp h, padicHaar_compl_zero_ae p] with y hy hy0
  have hy0' : y ≠ 0 := by simpa using hy0
  simpa only [extendPuncturedZero_coe p _ ⟨y, hy0'⟩, Pi.zero_apply] using hy hy0'

/-- Automatic local $L^r$ integrability on every compact subset $K \subseteq \mathbb{Q}_p^*$ for
$g \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ ($1 \le r$, $\alpha \ge 0$). -/
theorem MemPuncturedCentralBlock.memLp_compact {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α)
    {g : PuncturedPadic p → ℂ} (hg : MemPuncturedCentralBlock p r α g)
    {K : Set (PuncturedPadic p)} (hK : IsCompact K) :
    MemLp g (ENNReal.ofReal r) ((puncturedHaar p).restrict K) := by
  have hf : MemCentralBlock p r α (extendPuncturedZero p g) :=
    ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr hg.1,
      by rw [eCentralBlockNorm_extendPuncturedZero]; exact hg.2⟩
  have hK' : IsCompact ((Subtype.val : PuncturedPadic p → ℚ_[p]) '' K) :=
    hK.image continuous_subtype_val
  have hmem := (memLp_indicator_iff_restrict hK'.isClosed.measurableSet.nullMeasurableSet).mpr
    (hf.memLp_compact_punctured p hr hα hK' (by rintro _ ⟨x, -, rfl⟩; exact x.2))
  rw [← memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet,
    show K.indicator g =
      restrictPunctured p (((Subtype.val : PuncturedPadic p → ℚ_[p]) '' K).indicator
        (extendPuncturedZero p g)) by
      ext x; by_cases hx : x ∈ K <;> simp [hx, Subtype.val_injective.mem_set_image],
    memLp_iff, eLpNorm_restrictPunctured]
  exact hmem.eLpNorm_lt_top

/-- The punctured $p$-adic central block Banach space $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$. -/
structure PuncturedCentralBlockSpace (r α : ℝ) where
  /-- Underlying a.e. equivalence class in $L^0(\mathbb{Q}_p^*, \mathbb{C})$. -/
  toAEEqFun : PuncturedPadic p →ₘ[puncturedHaar p] ℂ
  /-- Finiteness of the punctured central block seminorm. -/
  mem : ePuncturedCentralBlockNorm p r α toAEEqFun < ⊤

namespace PuncturedCentralBlockSpace

variable {p}

@[ext] theorem ext {r α : ℝ} {u v : PuncturedCentralBlockSpace p r α}
    (h : u.toAEEqFun = v.toAEEqFun) : u = v := by cases u; cases v; congr

lemma smul_mem_aux {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) (c : 𝕜) (u : PuncturedCentralBlockSpace p r α) :
    ePuncturedCentralBlockNorm p r α (c • u.toAEEqFun : PuncturedPadic p →ₘ[puncturedHaar p] ℂ) <
      ⊤ := by
  rw [ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun)]
  exact (ePuncturedCentralBlockNorm_smul_le p r α c u.toAEEqFun).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top u.mem)

noncomputable instance instZero (r α : ℝ) : Zero (PuncturedCentralBlockSpace p r α) :=
  ⟨⟨0, by rw [ePuncturedCentralBlockNorm_congr_ae p AEEqFun.coeFn_zero,
    ePuncturedCentralBlockNorm_zero]; simp⟩⟩
noncomputable instance instNeg (r α : ℝ) : Neg (PuncturedCentralBlockSpace p r α) :=
  ⟨fun u ↦ ⟨-u.toAEEqFun, by
    rw [ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_neg u.toAEEqFun),
      ePuncturedCentralBlockNorm_neg]; exact u.mem⟩⟩
noncomputable instance instAdd (r α : ℝ) : Add (PuncturedCentralBlockSpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun + v.toAEEqFun, by
    rw [ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact (ePuncturedCentralBlockNorm_add_le p r α _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u.mem, v.mem⟩)⟩⟩
noncomputable instance instSub (r α : ℝ) : Sub (PuncturedCentralBlockSpace p r α) :=
  ⟨fun u v ↦ ⟨u.toAEEqFun - v.toAEEqFun, by rw [sub_eq_add_neg]; exact (u + -v).mem⟩⟩
noncomputable instance instSMulNat (r α : ℝ) : SMul ℕ (PuncturedCentralBlockSpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n u.toAEEqFun]; exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩
noncomputable instance instSMulInt (r α : ℝ) : SMul ℤ (PuncturedCentralBlockSpace p r α) :=
  ⟨fun n u ↦ ⟨n • u.toAEEqFun, by
    rw [← Int.cast_smul_eq_zsmul ℝ n u.toAEEqFun]; exact smul_mem_aux (𝕜 := ℝ) r α (n : ℝ) u⟩⟩
noncomputable instance instSMul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) : SMul 𝕜 (PuncturedCentralBlockSpace p r α) :=
  ⟨fun c u ↦ ⟨c • u.toAEEqFun, smul_mem_aux r α c u⟩⟩

@[simp, grind =] theorem toAEEqFun_zero (r α : ℝ) :
    (0 : PuncturedCentralBlockSpace p r α).toAEEqFun = 0 := rfl
@[simp, grind =] theorem toAEEqFun_neg {r α : ℝ} (u : PuncturedCentralBlockSpace p r α) :
    (-u).toAEEqFun = -u.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_add {r α : ℝ} (u v : PuncturedCentralBlockSpace p r α) :
    (u + v).toAEEqFun = u.toAEEqFun + v.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_sub {r α : ℝ} (u v : PuncturedCentralBlockSpace p r α) :
    (u - v).toAEEqFun = u.toAEEqFun - v.toAEEqFun := rfl
@[simp, grind =] theorem toAEEqFun_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ]
    [IsBoundedSMul 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {r α : ℝ} (c : 𝕜)
    (u : PuncturedCentralBlockSpace p r α) : (c • u).toAEEqFun = c • u.toAEEqFun := rfl

noncomputable instance instAddCommGroup (r α : ℝ) :
    AddCommGroup (PuncturedCentralBlockSpace p r α) :=
  Function.Injective.addCommGroup toAEEqFun (fun _ _ ↦ PuncturedCentralBlockSpace.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 ℂ] [IsBoundedSMul 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] (r α : ℝ) : Module 𝕜 (PuncturedCentralBlockSpace p r α) :=
  Function.Injective.module 𝕜 ⟨⟨toAEEqFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ PuncturedCentralBlockSpace.ext) (fun _ _ ↦ rfl)

instance instIsScalarTower (r α : ℝ) : IsScalarTower ℝ ℂ (PuncturedCentralBlockSpace p r α) where
  smul_assoc a b u := PuncturedCentralBlockSpace.ext (smul_assoc a b u.toAEEqFun)

/-- Constructor lifting $g$ satisfying `MemPuncturedCentralBlock p r α g` to
`PuncturedCentralBlockSpace p r α`. -/
@[expose]
noncomputable def ofFn {r α : ℝ} (g : PuncturedPadic p → ℂ)
    (hg : MemPuncturedCentralBlock p r α g) : PuncturedCentralBlockSpace p r α :=
  ⟨AEEqFun.mk g hg.1,
    (ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_mk g hg.1)).trans_lt hg.2⟩

theorem coeFn_ofFn {r α : ℝ} (g : PuncturedPadic p → ℂ)
    (hg : MemPuncturedCentralBlock p r α g) :
    ((ofFn g hg).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p] g :=
  AEEqFun.coeFn_mk g hg.1

noncomputable instance instNorm (r α : ℝ) : Norm (PuncturedCentralBlockSpace p r α) :=
  ⟨fun u ↦ puncturedCentralBlockNorm p r α u.toAEEqFun⟩

theorem norm_def {r α : ℝ} (u : PuncturedCentralBlockSpace p r α) :
    ‖u‖ = (ePuncturedCentralBlockNorm p r α u.toAEEqFun).toReal := rfl

@[simp, grind =] theorem norm_ofFn {r α : ℝ} (g : PuncturedPadic p → ℂ)
    (hg : MemPuncturedCentralBlock p r α g) :
    ‖(ofFn g hg : PuncturedCentralBlockSpace p r α)‖ = puncturedCentralBlockNorm p r α g := by
  rw [norm_def, puncturedCentralBlockNorm_def,
    ePuncturedCentralBlockNorm_congr_ae p (coeFn_ofFn g hg)]

section Normed

variable (r α : ℝ) [Fact (1 ≤ r)] [Fact (0 ≤ α)]

lemma normedSpaceCore : NormedSpace.Core ℂ (PuncturedCentralBlockSpace p r α) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      ePuncturedCentralBlockNorm_smul, ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def, toAEEqFun_add,
      ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_add u.toAEEqFun v.toAEEqFun)]
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨u.mem.ne, v.mem.ne⟩)
      (ePuncturedCentralBlockNorm_add_le p r α _ _)).trans_eq (ENNReal.toReal_add u.mem.ne v.mem.ne)
  norm_eq_zero_iff u := by
    rw [norm_def, ENNReal.toReal_eq_zero_iff, or_iff_left u.mem.ne,
      ePuncturedCentralBlockNorm_eq_zero_iff p (Fact.out : 1 ≤ r) (Fact.out : 0 ≤ α)]
    exact ⟨fun h0 ↦ PuncturedCentralBlockSpace.ext (AEEqFun.ext (h0.trans AEEqFun.coeFn_zero.symm)),
      fun hu0 ↦ by rw [hu0, toAEEqFun_zero]; exact AEEqFun.coeFn_zero⟩

noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (PuncturedCentralBlockSpace p r α) :=
  NormedAddCommGroup.ofCore (normedSpaceCore r α)

noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [IsScalarTower 𝕜 ℂ ℂ] : NormedSpace 𝕜 (PuncturedCentralBlockSpace p r α) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toAEEqFun_smul,
      ePuncturedCentralBlockNorm_congr_ae p (AEEqFun.coeFn_smul c u.toAEEqFun),
      ePuncturedCentralBlockNorm_smul, ENNReal.toReal_mul, toReal_eNorm]

end Normed

end PuncturedCentralBlockSpace

lemma memPuncturedCentralBlock_restrict_toAEEqFun {r α : ℝ}
    (u : CentralBlockSpace p r α) :
    MemPuncturedCentralBlock p r α (restrictPunctured p u.toAEEqFun) :=
  ⟨(aestronglyMeasurable_restrictPunctured_iff p).mpr u.toAEEqFun.aestronglyMeasurable,
    by rw [ePuncturedCentralBlockNorm_restrictPunctured]; exact u.mem⟩

lemma memCentralBlock_extend_toAEEqFun {r α : ℝ}
    (v : PuncturedCentralBlockSpace p r α) :
    MemCentralBlock p r α (extendPuncturedZero p v.toAEEqFun) :=
  ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr v.toAEEqFun.aestronglyMeasurable,
    by rw [eCentralBlockNorm_extendPuncturedZero]; exact v.mem⟩

/-- Canonical linear isometric equivalence
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p) \simeq_{\mathrm{li}} \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$
induced by restriction to $\mathbb{Q}_p^*$ and extension by zero at $0 \in \mathbb{Q}_p$. -/
@[expose]
noncomputable def centralBlockLinearIsometryEquivPunctured (r α : ℝ) [Fact (1 ≤ r)] [Fact (0 ≤ α)] :
    CentralBlockSpace p r α ≃ₗᵢ[ℂ] PuncturedCentralBlockSpace p r α where
  toFun u := PuncturedCentralBlockSpace.ofFn (restrictPunctured p u.toAEEqFun)
    (memPuncturedCentralBlock_restrict_toAEEqFun p u)
  invFun v := CentralBlockSpace.ofFn (extendPuncturedZero p v.toAEEqFun)
    (memCentralBlock_extend_toAEEqFun p v)
  map_add' u₁ u₂ := PuncturedCentralBlockSpace.ext <| AEEqFun.ext <| by
    let w₁ := PuncturedCentralBlockSpace.ofFn (restrictPunctured p u₁.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p u₁)
    let w₂ := PuncturedCentralBlockSpace.ofFn (restrictPunctured p u₂.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p u₂)
    filter_upwards [PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p (u₁ + u₂).toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p (u₁ + u₂)),
      AEEqFun.coeFn_add w₁.toAEEqFun w₂.toAEEqFun,
      PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p u₁.toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p u₁),
      PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p u₂.toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p u₂),
      (ae_puncturedHaar_iff p).mpr (AEEqFun.coeFn_add u₁.toAEEqFun u₂.toAEEqFun)]
      with x h1 h2 h3 h4 h5
    change _ = (w₁ + w₂).toAEEqFun x
    rw [h1, restrictPunctured_apply, CentralBlockSpace.toAEEqFun_add, h5, Pi.add_apply,
      PuncturedCentralBlockSpace.toAEEqFun_add, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c u := PuncturedCentralBlockSpace.ext <| AEEqFun.ext <| by
    let w := PuncturedCentralBlockSpace.ofFn (restrictPunctured p u.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p u)
    filter_upwards [PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p (c • u).toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p (c • u)),
      AEEqFun.coeFn_smul c w.toAEEqFun,
      PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p u.toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p u),
      (ae_puncturedHaar_iff p).mpr (AEEqFun.coeFn_smul c u.toAEEqFun)] with x h1 h2 h3 h4
    change _ = (c • w).toAEEqFun x
    rw [h1, restrictPunctured_apply, CentralBlockSpace.toAEEqFun_smul, h4, Pi.smul_apply,
      PuncturedCentralBlockSpace.toAEEqFun_smul, h2, Pi.smul_apply, h3]; rfl
  left_inv u := CentralBlockSpace.ext <| AEEqFun.ext <| by
    let w := PuncturedCentralBlockSpace.ofFn (restrictPunctured p u.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p u)
    filter_upwards [CentralBlockSpace.coeFn_ofFn (extendPuncturedZero p w.toAEEqFun)
        (memCentralBlock_extend_toAEEqFun p w),
      (ae_puncturedHaar_iff' p).mp (PuncturedCentralBlockSpace.coeFn_ofFn
        (restrictPunctured p u.toAEEqFun) (memPuncturedCentralBlock_restrict_toAEEqFun p u)),
      padicHaar_compl_zero_ae p] with y h1 h2 hy0
    have hy0' : y ≠ 0 := by simpa using hy0
    rw [h1, extendPuncturedZero_coe p _ ⟨y, hy0'⟩, h2 hy0', restrictPunctured_apply]
  right_inv v := PuncturedCentralBlockSpace.ext <| AEEqFun.ext <| by
    let u := CentralBlockSpace.ofFn (extendPuncturedZero p v.toAEEqFun)
      (memCentralBlock_extend_toAEEqFun p v)
    filter_upwards [PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p u.toAEEqFun)
        (memPuncturedCentralBlock_restrict_toAEEqFun p u),
      (ae_puncturedHaar_iff p).mpr (CentralBlockSpace.coeFn_ofFn
        (extendPuncturedZero p v.toAEEqFun) (memCentralBlock_extend_toAEEqFun p v))] with x h1 h2
    rw [h1, restrictPunctured_apply, h2, extendPuncturedZero_coe]
  norm_map' u := by
    change ‖PuncturedCentralBlockSpace.ofFn (restrictPunctured p u.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p u)‖ = ‖u‖
    rw [PuncturedCentralBlockSpace.norm_ofFn, puncturedCentralBlockNorm_def,
      ePuncturedCentralBlockNorm_restrictPunctured, CentralBlockSpace.norm_def]

instance PuncturedCentralBlockSpace.instCompleteSpace (r α : ℝ)
    [Fact (1 ≤ r)] [Fact (0 ≤ α)] : CompleteSpace (PuncturedCentralBlockSpace p r α) := by
  let e := centralBlockLinearIsometryEquivPunctured p r α
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun v hv ↦ ?_
  have hu : Summable (fun j ↦ ‖e.symm (v j)‖) := by simpa only [e.symm.norm_map] using hv
  obtain ⟨u, hu_sum⟩ := (Summable.of_norm hu : Summable fun j ↦ e.symm (v j))
  refine ⟨e u, ?_⟩
  have ht := (e.continuous.tendsto u).comp hu_sum.tendsto_sum_nat
  refine ht.congr fun n ↦ ?_
  simp only [Function.comp_apply, _root_.map_sum, e.apply_symm_apply]

end PuncturedBlock

/-! ### Hölder's Inequality for Morrey and Block Spaces -/

section HolderInequality

variable (p : ℕ) [Fact p.Prime]

/-- Single-block Hölder estimate: for Hölder-conjugate exponents $(r, r')$ and any central
$(r', \alpha)$-block $a$, $\int_{\mathbb{Q}_p}^- \|f(x) a(x)\|_e \, dx \le
\|f\|_{M_{r,\alpha}(\mathbb{Q}_p)}^e$. -/
theorem lintegral_enorm_mul_le_of_isCentralBlock {r r' α : ℝ} (hr : r.HolderConjugate r')
    {f a : ℚ_[p] → ℂ} (hf : AEStronglyMeasurable f (padicHaar p))
    (ha : IsCentralBlock p r' α a) :
    ∫⁻ x, ‖f x * a x‖ₑ ∂(padicHaar p) ≤ eCentralMorreyNorm p r α f := by
  rcases ha with ⟨ha_meas, n, hsupp, hnorm⟩
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal r') := hr.ennrealOfReal
  have hzero : ∀ x ∉ centralBall p n, ‖f x * a x‖ₑ = 0 := fun x hx ↦ by
    rw [Function.notMem_support.mp (fun h ↦ hx (hsupp h)), mul_zero, eNorm_zero]
  have hrestr : ∫⁻ x, ‖f x * a x‖ₑ ∂(padicHaar p) =
      ∫⁻ x in centralBall p n, ‖f x * a x‖ₑ ∂(padicHaar p) := by
    rw [← lintegral_indicator (measurableSet_centralBall p n)]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ centralBall p n <;> simp [hx, hzero x]
  have h1 : (∫⁻ x in centralBall p n, ‖f x * a x‖ₑ ∂(padicHaar p)) =
      eLpNorm (fun x ↦ f x * a x) 1 ((padicHaar p).restrict (centralBall p n)) :=
    (eLpNorm_one_eq_lintegral_eNorm (hf.mul ha_meas).restrict).symm
  rw [hrestr, h1]
  calc eLpNorm (fun x ↦ f x * a x) 1 ((padicHaar p).restrict (centralBall p n))
    _ ≤ eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p n)) *
          eLpNorm a (ENNReal.ofReal r') ((padicHaar p).restrict (centralBall p n)) := by
        have hmul : eLpNorm (f * a) 1 ((padicHaar p).restrict (centralBall p n)) ≤
            eLpNorm f (ENNReal.ofReal r) ((padicHaar p).restrict (centralBall p n)) *
              eLpNorm a (ENNReal.ofReal r') ((padicHaar p).restrict (centralBall p n)) := by
          simpa only [smul_eq_mul] using
            eLpNorm_smul_le_mul_eLpNorm (r := 1) hf.restrict ha_meas.restrict
        exact hmul
    _ ≤ ((padicHaar p (centralBall p n)) ^ α * eCentralMorreyNorm p r α f) *
          (padicHaar p (centralBall p n)) ^ (-α) :=
        mul_le_mul (eLpNorm_restrict_centralBall_le_mul_eCentralMorreyNorm p r α f n)
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hnorm)
          (by positivity) (by positivity)
    _ = eCentralMorreyNorm p r α f *
          ((padicHaar p (centralBall p n)) ^ α * (padicHaar p (centralBall p n)) ^ (-α)) := by ring
    _ = eCentralMorreyNorm p r α f := by
        rw [← ENNReal.rpow_add _ _ (padicHaar_centralBall_ne_zero' p n)
          (padicHaar_centralBall_ne_top' p n), add_neg_cancel, ENNReal.rpow_zero, mul_one]

/-- Extended Lebesgue Hölder inequality between `eCentralMorreyNorm` and `eCentralBlockNorm` for
Hölder-conjugate exponents $(r, r')$ and $\alpha \ge 0$. -/
theorem lintegral_enorm_mul_le_eCentralMorreyNorm_mul_eCentralBlockNorm
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 ≤ α)
    {f g : ℚ_[p] → ℂ} (hf : AEStronglyMeasurable f (padicHaar p)) :
    ∫⁻ x, ‖f x * g x‖ₑ ∂(padicHaar p) ≤
      eCentralMorreyNorm p r α f * eCentralBlockNorm p r' α g := by
  by_cases hf0 : eCentralMorreyNorm p r α f = 0
  · have hzero : (fun x ↦ ‖f x * g x‖ₑ) =ᵐ[padicHaar p] 0 :=
      ((eCentralMorreyNorm_eq_zero_iff p hr.pos).mp hf0).mono fun x hx ↦ by
        rw [Pi.zero_apply] at hx; simp [hx]
    rw [hf0, zero_mul, lintegral_congr_ae hzero]; simp
  by_cases hg0 : eCentralBlockNorm p r' α g = 0
  · have hr'1 : 1 ≤ r' := (Real.holderConjugate_iff.mp (Real.HolderConjugate.symm hr)).1.le
    have hzero : (fun x ↦ ‖f x * g x‖ₑ) =ᵐ[padicHaar p] 0 :=
      ((eCentralBlockNorm_eq_zero_iff p hr'1 hα).mp hg0).mono fun x hx ↦ by
        rw [Pi.zero_apply] at hx; simp [hx]
    rw [hg0, mul_zero, lintegral_congr_ae hzero]; simp
  by_cases hf_top : eCentralMorreyNorm p r α f = ⊤
  · rw [hf_top, ENNReal.top_mul hg0]; exact le_top
  refine le_mul_eCentralBlockNorm_of_forall_decomp p hf0 hf_top fun lam a hdec ↦ ?_
  have hae_le : ∀ᵐ x ∂(padicHaar p), ‖f x * g x‖ₑ ≤ ∑' k : ℕ, ‖lam k‖ₑ * ‖f x * a k x‖ₑ := by
    filter_upwards [hdec.2.2] with x hx
    have htend : Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, f x * (lam k • a k x)‖ₑ)
        atTop (𝓝 ‖f x * g x‖ₑ) := by
      have hm := (continuous_const_mul (f x)).tendsto (g x) |>.comp hx.tendsto_sum_nat
      simpa only [Function.comp_def, Finset.mul_sum] using
        continuous_eNorm.continuousAt.tendsto.comp hm
    refine le_of_tendsto' htend fun N ↦ ?_
    calc ‖∑ k ∈ Finset.range N, f x * (lam k • a k x)‖ₑ
      _ ≤ ∑ k ∈ Finset.range N, ‖f x * (lam k • a k x)‖ₑ := eNorm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, ‖lam k‖ₑ * ‖f x * a k x‖ₑ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_left_comm, eNorm_mul]
      _ ≤ ∑' k : ℕ, ‖lam k‖ₑ * ‖f x * a k x‖ₑ := sum_le_tsum (Finset.range N)
  calc ∫⁻ x, ‖f x * g x‖ₑ ∂(padicHaar p)
    _ ≤ ∫⁻ x, ∑' k : ℕ, ‖lam k‖ₑ * ‖f x * a k x‖ₑ ∂(padicHaar p) := lintegral_mono_ae hae_le
    _ = ∑' k : ℕ, ‖lam k‖ₑ * ∫⁻ x, ‖f x * a k x‖ₑ ∂(padicHaar p) := by
        rw [lintegral_tsum (f := fun k x ↦ ‖lam k‖ₑ * ‖f x * a k x‖ₑ)
          (fun k ↦ ((hf.mul (hdec.2.1 k).1).eNorm.const_mul _))]
        exact tsum_congr fun k ↦ lintegral_const_mul'' _ (hf.mul (hdec.2.1 k).1).eNorm
    _ ≤ ∑' k : ℕ, ‖lam k‖ₑ * eCentralMorreyNorm p r α f :=
        CompleteLattice.summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
          (lintegral_enorm_mul_le_of_isCentralBlock p hr hf (hdec.2.1 k)) (by positivity))
          CompleteLattice.summable
    _ = eCentralMorreyNorm p r α f * ∑' k : ℕ, ‖lam k‖ₑ := by rw [ENNReal.tsum_mul_right, mul_comm]

/-- Integrability of $x \mapsto f(x) g(x)$ on $\mathbb{Q}_p$ for $f \in M_{r,\alpha}(\mathbb{Q}_p)$
and $g \in \mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$ ($1 < r < \infty$, $\alpha \ge 0$). -/
theorem integrable_mul_of_memCentralMorrey_memCentralBlock
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 ≤ α)
    {f g : ℚ_[p] → ℂ} (hf : MemCentralMorrey p r α f) (hg : MemCentralBlock p r' α g) :
    Integrable (fun x ↦ f x * g x) (padicHaar p) :=
  ⟨hf.1.mul hg.1, hasFiniteIntegral_iff_eNorm.mpr <|
    (lintegral_enorm_mul_le_eCentralMorreyNorm_mul_eCentralBlockNorm p hr hα hf.1).trans_lt
      (ENNReal.mul_lt_top hf.2 hg.2)⟩

/-- Real-norm Hölder inequality between $M_{r,\alpha}(\mathbb{Q}_p)$ and
$\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$ for $\alpha \ge 0$. -/
theorem integral_norm_mul_le_centralMorreyNorm_mul_centralBlockNorm
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 ≤ α)
    {f g : ℚ_[p] → ℂ} (hf : MemCentralMorrey p r α f) (hg : MemCentralBlock p r' α g) :
    ∫ x, ‖f x * g x‖ ∂(padicHaar p) ≤ centralMorreyNorm p r α f * centralBlockNorm p r' α g := by
  rw [integral_norm_eq_lintegral_eNorm (f := fun x ↦ f x * g x) (hf.1.mul hg.1),
    centralMorreyNorm_def, centralBlockNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne)
    (lintegral_enorm_mul_le_eCentralMorreyNorm_mul_eCentralBlockNorm p hr hα hf.1)

/-- **Hölder's inequality for $M_{r,\alpha}(\mathbb{Q}_p)$ and
$\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$:** for $1 < r < \infty$ with conjugate exponent $r'$ and
$\alpha > 0$, every $f \in M_{r,\alpha}(\mathbb{Q}_p)$ and
$g \in \mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$ satisfy
$\int_{\mathbb{Q}_p} \|f(x) g(x)\| \, dx \le
\|f\|_{M_{r,\alpha}(\mathbb{Q}_p)} \|g\|_{\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)}$. -/
theorem holder_inequality_centralMorrey_centralBlock
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 < α)
    {f g : ℚ_[p] → ℂ} (hf : MemCentralMorrey p r α f) (hg : MemCentralBlock p r' α g) :
    ∫ x, ‖f x * g x‖ ∂(padicHaar p) ≤ centralMorreyNorm p r α f * centralBlockNorm p r' α g :=
  integral_norm_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr hα.le hf hg

/-- Norm bound on the Bochner integral $\int_{\mathbb{Q}_p} f(x) g(x) \, dx$ for
$f \in M_{r,\alpha}(\mathbb{Q}_p)$ and $g \in \mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$. -/
theorem norm_integral_mul_le_centralMorreyNorm_mul_centralBlockNorm
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 ≤ α)
    {f g : ℚ_[p] → ℂ} (hf : MemCentralMorrey p r α f) (hg : MemCentralBlock p r' α g) :
    ‖∫ x, f x * g x ∂(padicHaar p)‖ ≤ centralMorreyNorm p r α f * centralBlockNorm p r' α g :=
  (norm_integral_le_integral_norm _).trans
    (integral_norm_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr hα hf hg)

/-- Punctured counterpart of Hölder's inequality for $f \in M_{r,\alpha}(\mathbb{Q}_p)$ and
$g \in \mathfrak{B}_{r',\alpha}(\mathbb{Q}_p^*)$ on $\mathbb{Q}_p^*$. -/
theorem holder_inequality_centralMorrey_puncturedCentralBlock
    {r r' α : ℝ} (hr : r.HolderConjugate r') (hα : 0 < α)
    {f : ℚ_[p] → ℂ} {g : PuncturedPadic p → ℂ}
    (hf : MemCentralMorrey p r α f) (hg : MemPuncturedCentralBlock p r' α g) :
    ∫ x, ‖f x.1 * g x‖ ∂(puncturedHaar p) ≤
      centralMorreyNorm p r α f * puncturedCentralBlockNorm p r' α g := by
  have hg' : MemCentralBlock p r' α (extendPuncturedZero p g) :=
    ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr hg.1,
      by rw [eCentralBlockNorm_extendPuncturedZero]; exact hg.2⟩
  have heq : (∫ x, ‖f x.1 * g x‖ ∂(puncturedHaar p)) =
      ∫ y, ‖f y * extendPuncturedZero p g y‖ ∂(padicHaar p) := by
    simp_rw [← extendPuncturedZero_coe p g]
    have hm := (measurableEmbedding_puncturedPadicVal p).integral_map (μ := puncturedHaar p)
      (fun y ↦ ‖f y * extendPuncturedZero p g y‖)
    rwa [map_puncturedPadicVal_puncturedHaar, eq_comm] at hm
  rw [heq, puncturedCentralBlockNorm_def, ← eCentralBlockNorm_extendPuncturedZero p r' α g,
    ← centralBlockNorm_def]
  exact holder_inequality_centralMorrey_centralBlock p hr hα hf hg'

end HolderInequality

/-! ### Continuous Linear Duality Pairings -/

section DualityPairings

variable (p : ℕ) [Fact p.Prime] (r r' α : ℝ) [Fact (1 ≤ r)] [Fact (1 ≤ r')] [Fact (0 ≤ α)]

/-- Continuous bilinear integral pairing $(u, v) \mapsto \int_{\mathbb{Q}_p} u(x) v(x) \, dx$
between $M_{r,\alpha}(\mathbb{Q}_p)$ and $\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p)$. -/
@[expose]
noncomputable def morreyBlockPairing (hr : r.HolderConjugate r') :
    CentralMorreySpace p r α →L[ℂ] CentralBlockSpace p r' α →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun u v ↦ ∫ x, u.toAEEqFun x * v.toAEEqFun x ∂(padicHaar p))
      (fun u₁ u₂ v ↦ by
        have hu₁ : MemCentralMorrey p r α u₁.toAEEqFun :=
          ⟨u₁.toAEEqFun.aestronglyMeasurable, u₁.mem⟩
        have hu₂ : MemCentralMorrey p r α u₂.toAEEqFun :=
          ⟨u₂.toAEEqFun.aestronglyMeasurable, u₂.mem⟩
        have hv : MemCentralBlock p r' α v.toAEEqFun := ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩
        rw [← integral_add (integrable_mul_of_memCentralMorrey_memCentralBlock p hr Fact.out hu₁ hv)
          (integrable_mul_of_memCentralMorrey_memCentralBlock p hr Fact.out hu₂ hv)]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_add u₁.toAEEqFun u₂.toAEEqFun] with x hx
        rw [CentralMorreySpace.toAEEqFun_add, hx, Pi.add_apply, add_mul])
      (fun c u v ↦ by
        simp only [CentralMorreySpace.toAEEqFun_smul, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_smul c u.toAEEqFun] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun u v₁ v₂ ↦ by
        have hu : MemCentralMorrey p r α u.toAEEqFun := ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩
        have hv₁ : MemCentralBlock p r' α v₁.toAEEqFun :=
          ⟨v₁.toAEEqFun.aestronglyMeasurable, v₁.mem⟩
        have hv₂ : MemCentralBlock p r' α v₂.toAEEqFun :=
          ⟨v₂.toAEEqFun.aestronglyMeasurable, v₂.mem⟩
        rw [← integral_add (integrable_mul_of_memCentralMorrey_memCentralBlock p hr Fact.out hu hv₁)
          (integrable_mul_of_memCentralMorrey_memCentralBlock p hr Fact.out hu hv₂)]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_add v₁.toAEEqFun v₂.toAEEqFun] with x hx
        rw [CentralBlockSpace.toAEEqFun_add, hx, Pi.add_apply, mul_add])
      (fun c u v ↦ by
        simp only [CentralBlockSpace.toAEEqFun_smul, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [AEEqFun.coeFn_smul c v.toAEEqFun] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm]))
    1 fun u v ↦ by
      rw [one_mul]
      exact norm_integral_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr Fact.out
        ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩ ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩

@[simp, grind =] theorem morreyBlockPairing_apply (hr : r.HolderConjugate r')
    (u : CentralMorreySpace p r α) (v : CentralBlockSpace p r' α) :
    morreyBlockPairing p r r' α hr u v = ∫ x, u.toAEEqFun x * v.toAEEqFun x ∂(padicHaar p) := rfl

theorem norm_morreyBlockPairing_le_one (hr : r.HolderConjugate r') :
    ‖morreyBlockPairing p r r' α hr‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Norm-contractive duality embedding $M_{r,\alpha}(\mathbb{Q}_p) \to
(\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p))^*$. -/
@[expose]
noncomputable def centralMorreyToBlockDual (hr : r.HolderConjugate r') :
    CentralMorreySpace p r α →L[ℂ] StrongDual ℂ (CentralBlockSpace p r' α) :=
  morreyBlockPairing p r r' α hr

theorem norm_centralMorreyToBlockDual_le_one (hr : r.HolderConjugate r') :
    ‖centralMorreyToBlockDual p r r' α hr‖ ≤ 1 :=
  norm_morreyBlockPairing_le_one p r r' α hr

/-- Norm-contractive duality map $\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p) \to
(\widetilde{M}_{r,\alpha}(\mathbb{Q}_p))^*$ induced by restriction of the integral pairing to the
Zorko subspace $\widetilde{M}_{r,\alpha}(\mathbb{Q}_p)$. -/
@[expose]
noncomputable def centralBlockToZorkoDual (hr : r.HolderConjugate r') :
    CentralBlockSpace p r' α →L[ℂ] StrongDual ℂ (zorkoCentralMorreySubspace p r α) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ((morreyBlockPairing p r r' α hr).flip v).comp
        (zorkoCentralMorreySubspace p r α).subtypeL
      map_add' := fun v₁ v₂ ↦ by ext w; simp [map_add]
      map_smul' := fun c v ↦ by ext w; simp [map_smul] }
    1 fun v ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
      change ‖∫ x, (w : CentralMorreySpace p r α).toAEEqFun x * v.toAEEqFun x ∂(padicHaar p)‖ ≤
        ‖v‖ * ‖(w : CentralMorreySpace p r α)‖
      rw [mul_comm ‖v‖, CentralMorreySpace.norm_def, CentralBlockSpace.norm_def,
        ← centralMorreyNorm_def, ← centralBlockNorm_def]
      exact norm_integral_mul_le_centralMorreyNorm_mul_centralBlockNorm p hr Fact.out
        ⟨(w : CentralMorreySpace p r α).toAEEqFun.aestronglyMeasurable,
          (w : CentralMorreySpace p r α).mem⟩
        ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩

@[simp, grind =] theorem centralBlockToZorkoDual_apply (hr : r.HolderConjugate r')
    (v : CentralBlockSpace p r' α) (w : zorkoCentralMorreySubspace p r α) :
    centralBlockToZorkoDual p r r' α hr v w =
      ∫ x, (w : CentralMorreySpace p r α).toAEEqFun x * v.toAEEqFun x ∂(padicHaar p) := rfl

theorem norm_centralBlockToZorkoDual_le_one (hr : r.HolderConjugate r') :
    ‖centralBlockToZorkoDual p r r' α hr‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Injectivity of $M_{r,\alpha}(\mathbb{Q}_p) \to (\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p))^*$. -/
theorem injective_centralMorreyToBlockDual (hr : r.HolderConjugate r') :
    Function.Injective (centralMorreyToBlockDual p r r' α hr) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  have hball (N : ℕ) : u.toAEEqFun =ᵐ[(padicHaar p).restrict (centralBall p (N : ℤ))] 0 := by
    have hint : Integrable u.toAEEqFun ((padicHaar p).restrict (centralBall p (N : ℤ))) :=
      (MemCentralMorrey.locallyIntegrable p Fact.out
        ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩).integrableOn_isCompact
        (isCompact_centralBall p (N : ℤ))
    refine hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let E : Set ℚ_[p] := s ∩ centralBall p (N : ℤ)
    have hE_meas : MeasurableSet E := hs.inter (measurableSet_centralBall p (N : ℤ))
    have hE_mem : MemCentralBlock p r' α (E.indicator 1) := by
      have hmeas : AEStronglyMeasurable (E.indicator (1 : ℚ_[p] → ℂ)) (padicHaar p) :=
        aestronglyMeasurable_const.indicator hE_meas
      have hE_fin : padicHaar p E ≠ ⊤ :=
        ((measure_mono inter_subset_right).trans_lt
          (padicHaar_centralBall_ne_top' p (N : ℤ)).lt_top).ne
      have heLp_lt : eLpNorm (E.indicator (1 : ℚ_[p] → ℂ)) (ENNReal.ofReal r') (padicHaar p) < ⊤ :=
        (memLp_indicator_const (μ := padicHaar p) (ENNReal.ofReal r')
          hE_meas.nullMeasurableSet (1 : ℂ) (Or.inr hE_fin)).eLpNorm_lt_top
      set M : ℝ := (eLpNorm (E.indicator (1 : ℚ_[p] → ℂ)) (ENNReal.ofReal r')
        (padicHaar p)).toReal + 1
      set B : ℝ := ((padicHaar p (centralBall p (N : ℤ))) ^ (-α)).toReal
      have hM_pos : 0 < M := by positivity
      have hB_pos : 0 < B := ENNReal.toReal_pos (padicHaar_centralBall_rpow_ne_zero' p (-α) _)
        (padicHaar_centralBall_rpow_ne_top' p (-α) _)
      let b : ℚ_[p] → ℂ := (((B / M : ℝ) : ℂ)) • E.indicator 1
      have hb : IsCentralBlock p r' α b := by
        refine ⟨hmeas.const_smul _, N, fun x hx ↦ ?_, ?_⟩
        · rw [Function.mem_support] at hx
          by_contra hxN
          exact hx (by simp [b, E, Set.indicator_of_notMem (fun h : x ∈ E ↦ hxN h.2)])
        · calc eLpNorm b (ENNReal.ofReal r') (padicHaar p)
            _ = ENNReal.ofReal (B / M) * eLpNorm (E.indicator (1 : ℚ_[p] → ℂ))
                  (ENNReal.ofReal r') (padicHaar p) := by
                rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]
            _ ≤ ENNReal.ofReal (B / M) * ENNReal.ofReal M :=
                mul_le_mul_of_nonneg_left (by
                  rw [← ENNReal.ofReal_toReal heLp_lt.ne]
                  exact ENNReal.ofReal_le_ofReal (by dsimp only [M]; linarith)) (by positivity)
            _ = (padicHaar p (centralBall p (N : ℤ))) ^ (-α) := by
                rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hM_pos.ne']
                exact ENNReal.ofReal_toReal (padicHaar_centralBall_rpow_ne_top' p (-α) _)
      have h_eq : E.indicator (1 : ℚ_[p] → ℂ) = (((M / B : ℝ) : ℂ)) • b := by
        have hMB : (M / B) * (B / M) = 1 := by field_simp [hM_pos.ne', hB_pos.ne']
        ext x; simp only [b, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, hMB, Complex.ofReal_one, one_mul]
      rw [h_eq]; exact ⟨hb.1.const_smul _, by
        rw [eCentralBlockNorm_smul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top hb.memCentralBlock.2⟩
    have hpair := DFunLike.congr_fun hu (CentralBlockSpace.ofFn (E.indicator 1) hE_mem)
    simp only [zero_apply, centralMorreyToBlockDual, morreyBlockPairing_apply] at hpair
    rw [Measure.restrict_restrict hs, ← hpair, ← integral_indicator hE_meas]
    refine integral_congr_ae ?_
    filter_upwards [CentralBlockSpace.coeFn_ofFn (E.indicator 1) hE_mem] with x hx
    rw [hx]; by_cases hxE : x ∈ E <;> simp [hxE]
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ, x ∈ centralBall p (N : ℤ) → u.toAEEqFun x = 0 :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff' (measurableSet_centralBall p (N : ℤ))).mp (hball N)
  refine CentralMorreySpace.ext (AEEqFun.ext ?_)
  filter_upwards [hall, (AEEqFun.coeFn_zero : (0 : ℚ_[p] →ₘ[padicHaar p] ℂ) =ᵐ[padicHaar p] 0)]
    with x hx h0
  obtain ⟨k, hxk⟩ := mem_iUnion.mp (Eq.subset (iUnion_centralBall p).symm (mem_univ x))
  rw [CentralMorreySpace.toAEEqFun_zero, h0, Pi.zero_apply]
  exact hx k.natAbs (centralBall_mono p Int.le_natAbs hxk)

private lemma memCentralMorrey_annulus_indicator_schwartz {r α : ℝ} (hα : 0 ≤ α) (N : ℕ)
    {φ : ℚ_[p] → ℂ} (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
    MemCentralMorrey p r α
      ((centralBall p (N : ℤ) \ centralBall p (-(N : ℤ))).indicator φ) := by
  let AN : Set ℚ_[p] := centralBall p (N : ℤ) \ centralBall p (-(N : ℤ))
  have hAN_meas : MeasurableSet AN :=
    (measurableSet_centralBall p (N : ℤ)).diff (measurableSet_centralBall p (-(N : ℤ)))
  have hφ_lp : MemLp φ (ENNReal.ofReal r) (padicHaar p) :=
    (localSchwartz_continuous p hφ).memLp_of_hasCompactSupport
      (TauCeti.mem_localSchwartz_iff.mp hφ).2
  refine ⟨hφ_lp.aestronglyMeasurable.indicator hAN_meas, ?_⟩
  rw [eCentralMorreyNorm_def]
  refine (iSup_le fun k ↦ ?_).trans_lt
    (ENNReal.mul_lt_top (padicHaar_centralBall_rpow_ne_top' p (-α) (-(N : ℤ))).lt_top
      hφ_lp.eLpNorm_lt_top)
  rcases le_or_gt k (-(N : ℤ)) with hk | hk
  · have hzero : AN.indicator φ =ᵐ[(padicHaar p).restrict (centralBall p k)] 0 := by
      change ∀ᵐ x ∂((padicHaar p).restrict (centralBall p k)), AN.indicator φ x = 0
      rw [ae_restrict_iff' (measurableSet_centralBall p k)]
      exact Eventually.of_forall fun x hxk ↦ Set.indicator_of_notMem
        (fun hxAN : x ∈ AN ↦ hxAN.2 (centralBall_mono p hk hxk)) _
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero, mul_zero]; simp
  · have hrpow : (padicHaar p (centralBall p k)) ^ (-α) ≤
        (padicHaar p (centralBall p (-(N : ℤ)))) ^ (-α) := by
      rw [padicHaar_centralBall, padicHaar_centralBall,
        nat_rpow_zpow_eq_ofReal' p k, nat_rpow_zpow_eq_ofReal' p (-(N : ℤ)),
        ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos' p) k),
        ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos' p) (-(N : ℤ)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.rpow_intCast (p : ℝ) k, ← Real.rpow_intCast (p : ℝ) (-(N : ℤ)),
        ← Real.rpow_mul (prime_pos' p).le, ← Real.rpow_mul (prime_pos' p).le]
      refine Real.rpow_le_rpow_of_exponent_le (one_lt_prime_real' p).le ?_
      have hk_real : ((-(N : ℤ) : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk.le
      nlinarith
    have heLp : eLpNorm (AN.indicator φ) (ENNReal.ofReal r)
        ((padicHaar p).restrict (centralBall p k)) ≤
        eLpNorm φ (ENNReal.ofReal r) (padicHaar p) :=
      (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_indicator_le φ hAN_meas.nullMeasurableSet)
    exact mul_le_mul hrpow heLp (by positivity) (by positivity)

/-- Injectivity of $\mathfrak{B}_{r',\alpha}(\mathbb{Q}_p) \to
(\widetilde{M}_{r,\alpha}(\mathbb{Q}_p))^*$: the Zorko subspace separates all points of the
central block space. -/
theorem injective_centralBlockToZorkoDual (hr : r.HolderConjugate r') :
    Function.Injective (centralBlockToZorkoDual p r r' α hr) := by
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr Fact.out⟩
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal r') := hr.ennrealOfReal
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  let vf : ℚ_[p] → ℂ := v.toAEEqFun
  have hann (N : ℕ) :
      vf =ᵐ[(padicHaar p).restrict
        (centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)))] 0 := by
    let AN : Set ℚ_[p] := centralBall p (N : ℤ) \ centralBall p (-(N : ℤ))
    have hAN_open : IsOpen AN :=
      (isOpen_centralBall p (N : ℤ)).sdiff (isClosed_centralBall p (-(N : ℤ)))
    have hAN_closed : IsClosed AN :=
      (isClosed_centralBall p (N : ℤ)).sdiff (isOpen_centralBall p (-(N : ℤ)))
    have hAN_comp : IsCompact AN :=
      (isCompact_centralBall p (N : ℤ)).diff (isOpen_centralBall p (-(N : ℤ)))
    have hAN_meas : MeasurableSet AN := hAN_open.measurableSet
    have hAN_fin : ((padicHaar p).restrict AN) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Set.sdiff_subset).trans_lt
        (padicHaar_centralBall_ne_top' p (N : ℤ)).lt_top
    let _ : IsFiniteMeasure ((padicHaar p).restrict AN) := ⟨hAN_fin⟩
    have hv_lp : MemLp vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) :=
      (MemCentralBlock.memLp_compact_punctured p Fact.out Fact.out
        ⟨v.toAEEqFun.aestronglyMeasurable, v.mem⟩ hAN_comp fun x hx ↦
          (mem_puncturedPadic_iff p).mpr fun hx0 ↦
            hx.2 (hx0 ▸ zero_mem_centralBall p (-(N : ℤ))))
    have hv_int : Integrable vf ((padicHaar p).restrict AN) :=
      hv_lp.integrable (ENNReal.one_le_ofReal.mpr Fact.out)
    have hschwartz_zero (φ : ℚ_[p] → ℂ) (hφ : φ ∈ TauCeti.localSchwartz ℚ_[p]) :
        ∫ x in AN, φ x * vf x ∂(padicHaar p) = 0 := by
      let ψ : ℚ_[p] → ℂ := AN.indicator φ
      have hψ_S : ψ ∈ TauCeti.localSchwartz ℚ_[p] := by
        rcases TauCeti.mem_localSchwartz_iff.mp hφ with ⟨hφ_lc, _⟩
        rw [TauCeti.mem_localSchwartz_iff]
        refine ⟨(IsLocallyConstant.iff_eventually_eq ψ).mpr fun x ↦ ?_,
          HasCompactSupport.of_support_subset_isCompact hAN_comp
            (Function.support_subset_iff'.mpr fun _ hx ↦ Set.indicator_of_notMem hx _)⟩
        by_cases hx : x ∈ AN
        · filter_upwards [hAN_open.mem_nhds hx, hφ_lc.eventually_eq x] with y hyAN hyφ
          simp [ψ, hyAN, hx, hyφ]
        · filter_upwards [hAN_closed.isOpen_compl.mem_nhds hx] with y hyAN
          simp [ψ, Set.indicator_of_notMem hyAN, Set.indicator_of_notMem hx]
      have hψ_M := memCentralMorrey_annulus_indicator_schwartz p (r := r) (Fact.out : 0 ≤ α) N hφ
      have hψ_Z : CentralMorreySpace.ofFn ψ hψ_M ∈ zorkoCentralMorreySubspace p r α := by
        rw [zorkoCentralMorreySubspace_def]
        exact (schwartzMorreySubmodule p r α).le_topologicalClosure ⟨ψ, hψ_S, hψ_M, rfl⟩
      have hpair := DFunLike.congr_fun hv ⟨CentralMorreySpace.ofFn ψ hψ_M, hψ_Z⟩
      simp only [zero_apply, centralBlockToZorkoDual_apply] at hpair
      rw [← integral_indicator hAN_meas, ← hpair]
      refine integral_congr_ae ?_
      filter_upwards [CentralMorreySpace.coeFn_ofFn ψ hψ_M] with x hx
      rw [hx]; by_cases hxAN : x ∈ AN <;> simp [ψ, vf, hxAN]
    refine hv_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let E : Set ℚ_[p] := s ∩ AN
    have hE_meas : MeasurableSet E := hs.inter hAN_meas
    have hE_fin : padicHaar p E ≠ ⊤ :=
      ((measure_mono (inter_subset_right.trans Set.sdiff_subset)).trans_lt
        (padicHaar_centralBall_ne_top' p (N : ℤ)).lt_top).ne
    have hE_lp : MemLp (E.indicator (1 : ℚ_[p] → ℂ)) (ENNReal.ofReal r) (padicHaar p) :=
      memLp_indicator_const (μ := padicHaar p) (ENNReal.ofReal r) hE_meas.nullMeasurableSet
        (1 : ℂ) (Or.inr hE_fin)
    rw [Measure.restrict_restrict hs]
    have hnorm_zero : ‖∫ x in E, vf x ∂(padicHaar p)‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      set Cv : ℝ := (eLpNorm vf (ENNReal.ofReal r')
        ((padicHaar p).restrict AN)).toReal + 1
      have hCv_pos : 0 < Cv := by positivity
      have hε_pos : 0 < δ / Cv := div_pos hδ hCv_pos
      obtain ⟨_, hdist, ⟨φ, hφ_S, rfl⟩⟩ :=
        Metric.dense_iff.mp (dense_localSchwartz_lp p (r := r))
          (hE_lp.toLp (E.indicator 1)) (δ / Cv) hε_pos
      let hφ_lp : MemLp φ (ENNReal.ofReal r) (padicHaar p) :=
        (localSchwartz_continuous p hφ_S).memLp_of_hasCompactSupport
          (TauCeti.mem_localSchwartz_iff.mp hφ_S).2
      rw [Metric.mem_ball, dist_comm, dist_edist, Lp.edist_toLp_toLp] at hdist
      have hint_eq : ∫ x in E, vf x ∂(padicHaar p) =
          ∫ x in AN, (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x ∂(padicHaar p) := by
        have hsub_int : Integrable (fun x ↦ E.indicator (1 : ℚ_[p] → ℂ) x * vf x)
            ((padicHaar p).restrict AN) :=
          memLp_one_iff_integrable.mp ((hE_lp.restrict AN).smul (r := 1) hv_lp)
        have hφ_int : Integrable (fun x ↦ φ x * vf x) ((padicHaar p).restrict AN) :=
          memLp_one_iff_integrable.mp ((hφ_lp.restrict AN).smul (r := 1) hv_lp)
        have hE_eq : ∫ x in E, vf x ∂(padicHaar p) =
            ∫ x in AN, E.indicator (1 : ℚ_[p] → ℂ) x * vf x ∂(padicHaar p) := by
          rw [← integral_indicator hE_meas, ← integral_indicator hAN_meas]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          by_cases hxE : x ∈ E
          · simp [hxE, hxE.2]
          · by_cases hxAN : x ∈ AN <;> simp [hxE, hxAN]
        rw [hE_eq, ← sub_zero (∫ x in AN, E.indicator (1 : ℚ_[p] → ℂ) x * vf x ∂(padicHaar p)),
          ← hschwartz_zero φ hφ_S, ← integral_sub hsub_int hφ_int]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      rw [hint_eq]
      have hdiff_meas :=
        (hE_lp.aestronglyMeasurable.sub hφ_lp.aestronglyMeasurable).restrict (s := AN)
      have hprod_meas := hdiff_meas.mul hv_lp.aestronglyMeasurable
      have holder_enn : eLpNorm (fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) 1
          ((padicHaar p).restrict AN) ≤
          eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r) (padicHaar p) *
            eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) := by
        calc eLpNorm (fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) 1
                ((padicHaar p).restrict AN)
          _ ≤ eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r)
                ((padicHaar p).restrict AN) *
              eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) := by
              have hm : eLpNorm ((E.indicator (1 : ℚ_[p] → ℂ) - φ) * vf) 1
                  ((padicHaar p).restrict AN) ≤
                  eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r)
                    ((padicHaar p).restrict AN) *
                  eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) := by
                simpa only [smul_eq_mul] using
                  eLpNorm_smul_le_mul_eLpNorm (r := 1) hdiff_meas hv_lp.aestronglyMeasurable
              exact hm
          _ ≤ eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r) (padicHaar p) *
                eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) :=
              mul_le_mul_of_nonneg_right
                (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity)
      have hfin_rhs : eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r) (padicHaar p) *
          eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN) ≠ ⊤ :=
        ENNReal.mul_ne_top (hE_lp.sub hφ_lp).eLpNorm_lt_top.ne hv_lp.eLpNorm_lt_top.ne
      have hint_norm_eq :
          (∫ x in AN, ‖(E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x‖ ∂(padicHaar p)) =
            (eLpNorm (fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) 1
              ((padicHaar p).restrict AN)).toReal := by
        rw [integral_norm_eq_lintegral_eNorm
            (f := fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) hprod_meas,
          eLpNorm_one_eq_lintegral_eNorm
            (f := fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) hprod_meas]
      calc ‖∫ x in AN, (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x ∂(padicHaar p)‖
        _ ≤ ∫ x in AN, ‖(E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x‖ ∂(padicHaar p) :=
            norm_integral_le_integral_norm _
        _ = (eLpNorm (fun x ↦ (E.indicator (1 : ℚ_[p] → ℂ) x - φ x) * vf x) 1
              ((padicHaar p).restrict AN)).toReal := hint_norm_eq
        _ ≤ (eLpNorm (E.indicator (1 : ℚ_[p] → ℂ) - φ) (ENNReal.ofReal r) (padicHaar p)).toReal *
              (eLpNorm vf (ENNReal.ofReal r') ((padicHaar p).restrict AN)).toReal := by
            rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_mono hfin_rhs holder_enn
        _ ≤ (δ / Cv) * Cv := mul_le_mul hdist.le (by dsimp only [Cv]; linarith)
            ENNReal.toReal_nonneg hε_pos.le
        _ = δ := div_mul_cancel₀ δ hCv_pos.ne'
    exact norm_le_zero_iff.mp hnorm_zero
  have hall : ∀ᵐ x ∂(padicHaar p), ∀ N : ℕ,
      x ∈ centralBall p (N : ℤ) \ centralBall p (-(N : ℤ)) → v.toAEEqFun x = 0 :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff'
      ((measurableSet_centralBall p (N : ℤ)).diff
        (measurableSet_centralBall p (-(N : ℤ))))).mp (hann N)
  refine CentralBlockSpace.ext (AEEqFun.ext ?_)
  filter_upwards [hall, padicHaar_compl_zero_ae p,
    (AEEqFun.coeFn_zero : (0 : ℚ_[p] →ₘ[padicHaar p] ℂ) =ᵐ[padicHaar p] 0)] with x hx hx0 h0
  obtain ⟨N, hN⟩ := exists_mem_annulus_of_ne_zero p (by simpa using hx0)
  rw [CentralBlockSpace.toAEEqFun_zero, h0, Pi.zero_apply]
  exact hx N hN

end DualityPairings

end Papers.arxiv_2303_11652
