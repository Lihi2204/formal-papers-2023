module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.GroupZakBridges

/-!
# Characterization of Oblique TG-Duals via Infimum Cosine Angle (Theorem 4.1)

Formalization of the unnumbered oblique TG-dual theorem (Theorem 4.1, lines 965–991 of
`main.tex`) of S. Sarkar and N. K. Shukla, *A characterization of
MG Dual frames using infimum cosine angle* (`arXiv:2301.07448v1`), reducing `Γ`-TI oblique dual
frame existence to multiplication-invariant spaces via `groupZakTransform`.

## Main declarations

* `Papers.«arxiv-2301.07448».ZakLocalFramesReproducingExists`,
  `Papers.«arxiv-2301.07448».ZakUniformLocalFramesReproducingExists`: fiberwise Zak local
  reproducing-frame predicates (pointwise vs. uniform bounds).
* `Papers.«arxiv-2301.07448».obliqueTGDualExists_iff_continuousFrames_reproducing`:
  characterization of `ObliqueTGDualExists` via continuous `Γ`-TG frames and weak/strong
  reproducing expansions.
* `Papers.«arxiv-2301.07448».thm_4_1_i_iff_ii`, `Papers.«arxiv-2301.07448».thm_4_1_i_to_iii`,
  `Papers.«arxiv-2301.07448».thm_4_1_ii_to_iv`, `Papers.«arxiv-2301.07448».thm_4_1_iii_to_iv`:
  all sound implications from the source statement of Theorem 4.1.
* `Papers.«arxiv-2301.07448».thm_4_1_repaired_tfae`: repaired four-way equivalence with uniform
  fiberwise frame bounds and a uniform positive lower bound `δ > 0` on the Zak range-function
  infimum cosine angles.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2301.07448v1`), Section 4
  (`\label{Application}`, lines 965–991).
* Inherits the statement discrepancies from Theorem 1.3: the unrestricted converses `(iv) → (iii)`
  and `(iii) → (ii)` / `(i)` fail on `(ℝ, ℤ)` (see `GroupCounterexamples.lean`), and are repaired
  by uniform frame/angle bounds in `thm_4_1_repaired_tfae`. Verified under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal lp

section Theorem41

private lemma isHilbertFrame_submodule_congr {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U V : Submodule ℂ E} (hUV : U = V) {v w : ι → E}
    (hvw : ∀ i, v i = w i) (hvU : ∀ i, v i ∈ U) (hwV : ∀ i, w i ∈ V) {A B : ℝ}
    (h : InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨v i, hvU i⟩ : U)) A B) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨w i, hwV i⟩ : V)) A B := by
  subst hUV
  have hfun : (fun i ↦ (⟨v i, hvU i⟩ : U)) = fun i ↦ (⟨w i, hwV i⟩ : U) :=
    funext fun i ↦ Subtype.ext (hvw i)
  rwa [← hfun]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Existence of `L²(G)` families `f', g'` whose Zak transforms form a.e. pointwise finite
Hilbert frames (with possibly varying fiberwise frame bounds) and mutually reproduce
`zakRangeFunction Γ μG A α` and `zakRangeFunction Γ μG B α` a.e. -/
def ZakLocalFramesReproducingExists {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) : Prop :=
  ∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG),
    ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
            zakRangeFunction Γ μG A α)) A₁ B₁) ∧
      (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i,
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
            zakRangeFunction Γ μG B α)) A₂ B₂) ∧
      (∀ i,
        (groupZakTransform Γ μG (f' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          zakRangeFunction Γ μG A α ∧
        (groupZakTransform Γ μG (g' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          zakRangeFunction Γ μG B α) ∧
      (∀ u ∈ zakRangeFunction Γ μG A α,
        u = ∑ i : Fin r,
          ⟪(groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
      (∀ v ∈ zakRangeFunction Γ μG B α,
        v = ∑ i : Fin r,
          ⟪(groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)

/-- Definitional characterization of `ZakLocalFramesReproducingExists`. -/
theorem zakLocalFramesReproducingExists_def {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ZakLocalFramesReproducingExists Γ μG A B = (∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG),
      ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i,
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG A α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
              zakRangeFunction Γ μG A α)) A₁ B₁) ∧
        (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i,
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG B α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
              zakRangeFunction Γ μG B α)) A₂ B₂) ∧
        (∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α ∧
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α) ∧
        (∀ u ∈ zakRangeFunction Γ μG A α,
          u = ∑ i : Fin r,
            ⟪(groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
              (groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
        (∀ v ∈ zakRangeFunction Γ μG B α,
          v = ∑ i : Fin r,
            ⟪(groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
              (groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)) := by rfl

/-- Characterization of `ZakLocalFramesReproducingExists`. -/
@[simp, grind =]
theorem zakLocalFramesReproducingExists_iff {ι κ : Type*} {Γ : Subgroup G} [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μG : Measure G} [SigmaFinite μG] [μG.IsMulLeftInvariant]
    {A : ι → Lp ℂ 2 μG} {B : κ → Lp ℂ 2 μG} :
    ZakLocalFramesReproducingExists Γ μG A B ↔ ∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG),
      ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i,
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG A α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
              zakRangeFunction Γ μG A α)) A₁ B₁) ∧
        (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i,
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG B α,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
              zakRangeFunction Γ μG B α)) A₂ B₂) ∧
        (∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α ∧
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α) ∧
        (∀ u ∈ zakRangeFunction Γ μG A α,
          u = ∑ i : Fin r,
            ⟪(groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
              (groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
        (∀ v ∈ zakRangeFunction Γ μG B α,
          v = ∑ i : Fin r,
            ⟪(groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
              (groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) := by rfl

/-- Equivalence between `ZakLocalFramesReproducingExists` and `LocalFramesReproducingExists`
on the Zak-transformed generator families. -/
theorem zakLocalFramesReproducingExists_iff_localFramesReproducingExists {ι κ : Type*}
    (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ZakLocalFramesReproducingExists Γ μG A B ↔
      LocalFramesReproducingExists (TauCeti.haarProb (PontryaginDual Γ))
        (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j)) := by
  rw [zakLocalFramesReproducingExists_iff, localFramesReproducingExists_iff]
  constructor
  · rintro ⟨r, f', g', hae⟩
    refine ⟨r, fun i ↦ groupZakTransform Γ μG (f' i), fun i ↦ groupZakTransform Γ μG (g' i), ?_⟩
    filter_upwards [hae] with α ⟨⟨A₁, B₁, h1⟩, ⟨A₂, B₂, h2⟩, hmem, hrepA, hrepB⟩
    refine ⟨⟨A₁, B₁, fun hm ↦ ?_⟩, ⟨A₂, B₂, fun hm ↦ ?_⟩, ?_, ?_, ?_⟩
    · have hm' : ∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α := by
        simpa only [zakRangeFunction_apply] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG A α) (fun _ ↦ rfl)
        hm' hm (h1 hm')
    · have hm' : ∀ i,
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α := by
        simpa only [zakRangeFunction_apply] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG B α) (fun _ ↦ rfl)
        hm' hm (h2 hm')
    · simpa only [zakRangeFunction_apply] using hmem
    · simpa only [zakRangeFunction_apply] using hrepA
    · simpa only [zakRangeFunction_apply] using hrepB
  · rintro ⟨r, F', G', hae⟩
    let Z := groupZakTransform Γ μG
    have hZF : ∀ i, groupZakTransform Γ μG (Z.symm (F' i)) = F' i :=
      fun i ↦ Z.apply_symm_apply (F' i)
    have hZG : ∀ i, groupZakTransform Γ μG (Z.symm (G' i)) = G' i :=
      fun i ↦ Z.apply_symm_apply (G' i)
    refine ⟨r, fun i ↦ Z.symm (F' i), fun i ↦ Z.symm (G' i), ?_⟩
    filter_upwards [hae] with α hα
    obtain ⟨⟨A₁, B₁, h1⟩, ⟨A₂, B₂, h2⟩, hmem, hrepA, hrepB⟩ := hα
    refine ⟨⟨A₁, B₁, fun hm ↦ ?_⟩, ⟨A₂, B₂, fun hm ↦ ?_⟩, ?_, ?_, ?_⟩
    · have hm' : ∀ i, (F' i : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α := by
        simpa only [zakRangeFunction_apply, hZF] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG A α).symm
        (fun i ↦ congrArg (fun z : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
          (TauCeti.haarProb (PontryaginDual Γ)) ↦
            (z : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) (hZF i).symm)
        hm' hm (h1 hm')
    · have hm' : ∀ i, (G' i : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          rangeFunction (fun j ↦ groupZakTransform Γ μG (B j)) α := by
        simpa only [zakRangeFunction_apply, hZG] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG B α).symm
        (fun i ↦ congrArg (fun z : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
          (TauCeti.haarProb (PontryaginDual Γ)) ↦
            (z : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) (hZG i).symm)
        hm' hm (h2 hm')
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hmem
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hrepA
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hrepB

/-- Existence of `L²(G)` families `f', g'` whose Zak transforms form a.e. pointwise finite
Hilbert frames with uniform global frame bounds `0 < A₀ ≤ B₀` and mutually reproduce
`zakRangeFunction Γ μG A α` and `zakRangeFunction Γ μG B α` a.e. -/
def ZakUniformLocalFramesReproducingExists {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) : Prop :=
  ∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧
    ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
      (∀ hmem : ∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
            zakRangeFunction Γ μG A α)) A₀ B₀) ∧
      (∀ hmem : ∀ i,
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
            zakRangeFunction Γ μG B α)) A₀ B₀) ∧
      (∀ i,
        (groupZakTransform Γ μG (f' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          zakRangeFunction Γ μG A α ∧
        (groupZakTransform Γ μG (g' i) :
          PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          zakRangeFunction Γ μG B α) ∧
      (∀ u ∈ zakRangeFunction Γ μG A α,
        u = ∑ i : Fin r,
          ⟪(groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
      (∀ v ∈ zakRangeFunction Γ μG B α,
        v = ∑ i : Fin r,
          ⟪(groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)

/-- Definitional characterization of `ZakUniformLocalFramesReproducingExists`. -/
theorem zakUniformLocalFramesReproducingExists_def {ι κ : Type*} (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] (μG : Measure G) [SigmaFinite μG]
    [μG.IsMulLeftInvariant] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ZakUniformLocalFramesReproducingExists Γ μG A B =
      (∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧
        ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
          (∀ hmem : ∀ i,
              (groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
                zakRangeFunction Γ μG A α,
            InnerProductSpace.IsHilbertFrame ℂ
              (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
                zakRangeFunction Γ μG A α)) A₀ B₀) ∧
          (∀ hmem : ∀ i,
              (groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
                zakRangeFunction Γ μG B α,
            InnerProductSpace.IsHilbertFrame ℂ
              (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
                zakRangeFunction Γ μG B α)) A₀ B₀) ∧
          (∀ i,
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG A α ∧
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG B α) ∧
          (∀ u ∈ zakRangeFunction Γ μG A α,
            u = ∑ i : Fin r,
              ⟪(groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
                (groupZakTransform Γ μG (f' i) :
                  PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
          (∀ v ∈ zakRangeFunction Γ μG B α,
            v = ∑ i : Fin r,
              ⟪(groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
                (groupZakTransform Γ μG (g' i) :
                  PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α)) := by rfl

/-- Characterization of `ZakUniformLocalFramesReproducingExists`. -/
@[simp, grind =]
theorem zakUniformLocalFramesReproducingExists_iff {ι κ : Type*} {Γ : Subgroup G}
    [DiscreteTopology Γ] [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] {μG : Measure G} [SigmaFinite μG]
    [μG.IsMulLeftInvariant] {A : ι → Lp ℂ 2 μG} {B : κ → Lp ℂ 2 μG} :
    ZakUniformLocalFramesReproducingExists Γ μG A B ↔
      ∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧
        ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
          (∀ hmem : ∀ i,
              (groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
                zakRangeFunction Γ μG A α,
            InnerProductSpace.IsHilbertFrame ℂ
              (fun i ↦ (⟨(groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
                zakRangeFunction Γ μG A α)) A₀ B₀) ∧
          (∀ hmem : ∀ i,
              (groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
                zakRangeFunction Γ μG B α,
            InnerProductSpace.IsHilbertFrame ℂ
              (fun i ↦ (⟨(groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, hmem i⟩ :
                zakRangeFunction Γ μG B α)) A₀ B₀) ∧
          (∀ i,
            (groupZakTransform Γ μG (f' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG A α ∧
            (groupZakTransform Γ μG (g' i) :
              PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
              zakRangeFunction Γ μG B α) ∧
          (∀ u ∈ zakRangeFunction Γ μG A α,
            u = ∑ i : Fin r,
              ⟪(groupZakTransform Γ μG (g' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, u⟫_ℂ •
                (groupZakTransform Γ μG (f' i) :
                  PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) ∧
          (∀ v ∈ zakRangeFunction Γ μG B α,
            v = ∑ i : Fin r,
              ⟪(groupZakTransform Γ μG (f' i) :
                PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α, v⟫_ℂ •
                (groupZakTransform Γ μG (g' i) :
                  PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) := by rfl

/-- Equivalence between `ZakUniformLocalFramesReproducingExists` and
`UniformLocalFramesReproducingExists` on the Zak-transformed generator families. -/
theorem zakUniformLocalFramesReproducingExists_iff_uniformLocalFramesReproducingExists
    {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ZakUniformLocalFramesReproducingExists Γ μG A B ↔
      UniformLocalFramesReproducingExists (TauCeti.haarProb (PontryaginDual Γ))
        (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j)) := by
  rw [zakUniformLocalFramesReproducingExists_iff, uniformLocalFramesReproducingExists_iff]
  constructor
  · rintro ⟨r, f', g', A₀, B₀, hA₀, hAB, hae⟩
    refine ⟨r, fun i ↦ groupZakTransform Γ μG (f' i), fun i ↦ groupZakTransform Γ μG (g' i),
      A₀, B₀, hA₀, hAB, ?_⟩
    filter_upwards [hae] with α ⟨h1, h2, hmem, hrepA, hrepB⟩
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, ?_, ?_, ?_⟩
    · have hm' : ∀ i,
          (groupZakTransform Γ μG (f' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG A α := by
        simpa only [zakRangeFunction_apply] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG A α) (fun _ ↦ rfl)
        hm' hm (h1 hm')
    · have hm' : ∀ i,
          (groupZakTransform Γ μG (g' i) :
            PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
            zakRangeFunction Γ μG B α := by
        simpa only [zakRangeFunction_apply] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG B α) (fun _ ↦ rfl)
        hm' hm (h2 hm')
    · simpa only [zakRangeFunction_apply] using hmem
    · simpa only [zakRangeFunction_apply] using hrepA
    · simpa only [zakRangeFunction_apply] using hrepB
  · rintro ⟨r, F', G', A₀, B₀, hA₀, hAB, hae⟩
    let Z := groupZakTransform Γ μG
    have hZF : ∀ i, groupZakTransform Γ μG (Z.symm (F' i)) = F' i :=
      fun i ↦ Z.apply_symm_apply (F' i)
    have hZG : ∀ i, groupZakTransform Γ μG (Z.symm (G' i)) = G' i :=
      fun i ↦ Z.apply_symm_apply (G' i)
    refine ⟨r, fun i ↦ Z.symm (F' i), fun i ↦ Z.symm (G' i), A₀, B₀, hA₀, hAB, ?_⟩
    filter_upwards [hae] with α hα
    obtain ⟨h1, h2, hmem, hrepA, hrepB⟩ := hα
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, ?_, ?_, ?_⟩
    · have hm' : ∀ i, (F' i : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          rangeFunction (fun i ↦ groupZakTransform Γ μG (A i)) α := by
        simpa only [zakRangeFunction_apply, hZF] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG A α).symm
        (fun i ↦ congrArg (fun z : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
          (TauCeti.haarProb (PontryaginDual Γ)) ↦
            (z : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) (hZF i).symm)
        hm' hm (h1 hm')
    · have hm' : ∀ i, (G' i : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α ∈
          rangeFunction (fun j ↦ groupZakTransform Γ μG (B j)) α := by
        simpa only [zakRangeFunction_apply, hZG] using hm
      exact isHilbertFrame_submodule_congr (zakRangeFunction_apply Γ μG B α).symm
        (fun i ↦ congrArg (fun z : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2
          (TauCeti.haarProb (PontryaginDual Γ)) ↦
            (z : PontryaginDual Γ → Lp ℂ 2 (rightCosetMeasure Γ μG)) α) (hZG i).symm)
        hm' hm (h2 hm')
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hmem
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hrepA
    · simpa only [zakRangeFunction_apply, hZF, hZG] using hrepB

/-- Characterization of `ObliqueTGDualExists`: existence of `f', g'` in `tgSpace Γ μG A` and
`tgSpace Γ μG B` whose `Γ`-TG systems are continuous frames for `tgSpace Γ μG A` and
`tgSpace Γ μG B` satisfying weak integral and strong `HasSum` reproducing expansions on
`tgSpace Γ μG A` and `tgSpace Γ μG B`. -/
theorem obliqueTGDualExists_iff_continuousFrames_reproducing
    {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ObliqueTGDualExists Γ μG A B ↔
      ∃ (r : ℕ) (f' g' : Fin r → Lp ℂ 2 μG),
        (∀ i : Fin r, f' i ∈ tgSpace Γ μG A) ∧
        (∀ i : Fin r, g' i ∈ tgSpace Γ μG B) ∧
        (∃ A₁ B₁ : ℝ, IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
          (tgSystem Γ μG f') (tgSpace Γ μG A) A₁ B₁) ∧
        (∃ A₂ B₂ : ℝ, IsContinuousFrame ((Measure.count : Measure Γ).prod Measure.count)
          (tgSystem Γ μG g') (tgSpace Γ μG B) A₂ B₂) ∧
        (∀ f ∈ tgSpace Γ μG A, ∀ ψ : Lp ℂ 2 μG,
          ⟪f, ψ⟫_ℂ = ∫ p : Γ × Fin r,
              ⟪f, tgSystem Γ μG g' p⟫_ℂ * ⟪tgSystem Γ μG f' p, ψ⟫_ℂ
                ∂((Measure.count : Measure Γ).prod Measure.count) ∧
          ⟪f, ψ⟫_ℂ = ∑ i : Fin r, ∫ γ : Γ,
              ⟪f, tgSystem Γ μG g' (γ, i)⟫_ℂ * ⟪tgSystem Γ μG f' (γ, i), ψ⟫_ℂ
                ∂Measure.count) ∧
        (∀ h ∈ tgSpace Γ μG B, ∀ ψ : Lp ℂ 2 μG,
          ⟪h, ψ⟫_ℂ = ∫ p : Γ × Fin r,
              ⟪h, tgSystem Γ μG f' p⟫_ℂ * ⟪tgSystem Γ μG g' p, ψ⟫_ℂ
                ∂((Measure.count : Measure Γ).prod Measure.count) ∧
          ⟪h, ψ⟫_ℂ = ∑ i : Fin r, ∫ γ : Γ,
              ⟪h, tgSystem Γ μG f' (γ, i)⟫_ℂ * ⟪tgSystem Γ μG g' (γ, i), ψ⟫_ℂ
                ∂Measure.count) ∧
        (∀ f ∈ tgSpace Γ μG A,
          HasSum (fun p : Γ × Fin r ↦ ⟪tgSystem Γ μG g' p, f⟫_ℂ • tgSystem Γ μG f' p) f) ∧
        (∀ h ∈ tgSpace Γ μG B,
          HasSum (fun p : Γ × Fin r ↦ ⟪tgSystem Γ μG f' p, h⟫_ℂ • tgSystem Γ μG g' p) h) := by
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  constructor
  · intro hOblEx
    obtain ⟨r, f', g', hObl, hspA, hspB⟩ := obliqueTGDualExists_iff.1 hOblEx
    obtain ⟨A₁, B₁, _, hf'_frame, hg'_bess, _⟩ :=
      isAlternateTGDual_iff.1 (isObliqueTGDual_iff.1 hObl).1
    obtain ⟨A₂, B₂, _, hg'_frame, hf'_bess, _⟩ :=
      isAlternateTGDual_iff.1 (isObliqueTGDual_iff.1 hObl).2
    refine ⟨r, f', g',
      fun i ↦ hspA ▸ generator_mem_tgSpace Γ μG f' i,
      fun i ↦ hspB ▸ generator_mem_tgSpace Γ μG g' i,
      ⟨A₁, B₁, hspA ▸ hf'_frame⟩, ⟨A₂, B₂, hspB ▸ hg'_frame⟩,
      fun f hf ψ ↦ ?_, fun h hh ψ ↦ ?_,
      fun f hf ↦ (isObliqueTGDual_iff.1 hObl).1.hasSum_reproducing (hspA.symm ▸ hf),
      fun h hh ↦ (isObliqueTGDual_iff.1 hObl).2.hasSum_reproducing (hspB.symm ▸ hh)⟩
    · have hf' : f ∈ tgSpace Γ μG f' := hspA.symm ▸ hf
      have hsum := hObl.inner_reproducing_left hf' ψ
      have hint : Integrable
          (fun p : Γ × Fin r ↦ ⟪f, tgSystem Γ μG g' p⟫_ℂ * ⟪tgSystem Γ μG f' p, ψ⟫_ℂ)
          ((Measure.count : Measure Γ).prod Measure.count) := by
        refine (L2.integrable_inner (hg'_bess.analysisCLM f)
          (hf'_frame.isContinuousBessel.analysisCLM ψ)).congr ?_
        filter_upwards [hg'_bess.analysisCLM_coeFn_ae f,
          hf'_frame.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact ⟨by rw [integral_prod_count hint]; exact hsum, hsum⟩
    · have hh' : h ∈ tgSpace Γ μG g' := hspB.symm ▸ hh
      have hsum := hObl.inner_reproducing_right hh' ψ
      have hint : Integrable
          (fun p : Γ × Fin r ↦ ⟪h, tgSystem Γ μG f' p⟫_ℂ * ⟪tgSystem Γ μG g' p, ψ⟫_ℂ)
          ((Measure.count : Measure Γ).prod Measure.count) := by
        refine (L2.integrable_inner (hf'_bess.analysisCLM h)
          (hg'_frame.isContinuousBessel.analysisCLM ψ)).congr ?_
        filter_upwards [hf'_bess.analysisCLM_coeFn_ae h,
          hg'_frame.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact ⟨by rw [integral_prod_count hint]; exact hsum, hsum⟩
  · rintro ⟨r, f', g', hf'_mem, hg'_mem, ⟨A₁, B₁, hf'_frame⟩, ⟨A₂, B₂, hg'_frame⟩,
      hrepA, hrepB, -, -⟩
    have hspA : tgSpace Γ μG f' = tgSpace Γ μG A := by
      refine le_antisymm ?_ fun f hf ↦ ?_
      · rw [tgSpace_def]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (isClosed_tgSpace Γ μG A)
        rintro _ ⟨⟨γ, i⟩, rfl⟩
        rw [tgSystem_apply]
        exact (isTranslationInvariant_tgSpace Γ μG A).translate_mem γ (hf'_mem i)
      · rw [← hf'_frame.synthesisCLM_canonicalDual_analysisCLM hf]
        exact hf'_frame.isContinuousBessel.synthesisCLM_mem
          (isClosed_tgSpace Γ μG f') (tgSystem_mem_tgSpace Γ μG f') _
    have hspB : tgSpace Γ μG g' = tgSpace Γ μG B := by
      refine le_antisymm ?_ fun h hh ↦ ?_
      · rw [tgSpace_def]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (isClosed_tgSpace Γ μG B)
        rintro _ ⟨⟨γ, i⟩, rfl⟩
        rw [tgSystem_apply]
        exact (isTranslationInvariant_tgSpace Γ μG B).translate_mem γ (hg'_mem i)
      · rw [← hg'_frame.synthesisCLM_canonicalDual_analysisCLM hh]
        exact hg'_frame.isContinuousBessel.synthesisCLM_mem
          (isClosed_tgSpace Γ μG g') (tgSystem_mem_tgSpace Γ μG g') _
    let Z := groupZakTransform Γ μG
    have hmgA :
        mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ) (fun i ↦ Z (f' i)) =
          mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun i ↦ groupZakTransform Γ μG (A i)) := by
      rw [← map_tgSpace_groupZakTransform Γ μG f', ← map_tgSpace_groupZakTransform Γ μG A, hspA]
    have hmgB :
        mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ) (fun i ↦ Z (g' i)) =
          mgSpace (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun j ↦ groupZakTransform Γ μG (B j)) := by
      rw [← map_tgSpace_groupZakTransform Γ μG g', ← map_tgSpace_groupZakTransform Γ μG B, hspB]
    rw [obliqueTGDualExists_iff_obliqueMGDualExists,
      obliqueMGDualExists_iff_continuousFrames_reproducing isParsevalDetermining_dualEvalLp]
    refine ⟨r, fun i ↦ Z (f' i), fun i ↦ Z (g' i),
      fun i ↦ (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG A (f' i)).1 (hf'_mem i),
      fun i ↦ (mem_tgSpace_iff_groupZakTransform_mem_mgSpace Γ μG B (g' i)).1 (hg'_mem i),
      ⟨A₁, B₁, by
        rw [← hmgA]
        exact (isContinuousFrame_tgSystem_iff Γ μG f' A₁ B₁).1
          (by rw [hspA]; exact hf'_frame)⟩,
      ⟨A₂, B₂, by
        rw [← hmgB]
        exact (isContinuousFrame_tgSystem_iff Γ μG g' A₂ B₂).1
          (by rw [hspB]; exact hg'_frame)⟩,
      fun F hF Ψ ↦ ?_, fun H hH Ψ ↦ ?_⟩
    · have hf : Z.symm F ∈ tgSpace Γ μG A := by
        rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace]
        change Z (Z.symm F) ∈ _
        rw [Z.apply_symm_apply F]
        exact hF
      have hinnerF : ⟪F, Ψ⟫_ℂ = ⟪Z.symm F, Z.symm Ψ⟫_ℂ :=
        calc ⟪F, Ψ⟫_ℂ = ⟪Z (Z.symm F), Z (Z.symm Ψ)⟫_ℂ := by
                rw [Z.apply_symm_apply F, Z.apply_symm_apply Ψ]
          _ = ⟪Z.symm F, Z.symm Ψ⟫_ℂ := Z.inner_map_map _ _
      have hinner1 : ∀ p : Γ × Fin r,
          ⟪F, mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun i ↦ Z (g' i)) p⟫_ℂ =
            ⟪Z.symm F, tgSystem Γ μG g' p⟫_ℂ := fun p ↦
        calc ⟪F, mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
                (fun i ↦ Z (g' i)) p⟫_ℂ
              = ⟪Z (Z.symm F), Z (tgSystem Γ μG g' p)⟫_ℂ := by
                  rw [Z.apply_symm_apply F, groupZakTransform_tgSystem]
            _ = ⟪Z.symm F, tgSystem Γ μG g' p⟫_ℂ := Z.inner_map_map _ _
      have hinner2 : ∀ p : Γ × Fin r,
          ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun i ↦ Z (f' i)) p, Ψ⟫_ℂ =
            ⟪tgSystem Γ μG f' p, Z.symm Ψ⟫_ℂ := fun p ↦
        calc ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
                (fun i ↦ Z (f' i)) p, Ψ⟫_ℂ
              = ⟪Z (tgSystem Γ μG f' p), Z (Z.symm Ψ)⟫_ℂ := by
                  rw [groupZakTransform_tgSystem, Z.apply_symm_apply Ψ]
            _ = ⟪tgSystem Γ μG f' p, Z.symm Ψ⟫_ℂ := Z.inner_map_map _ _
      simp_rw [hinnerF, hinner1, hinner2]
      exact hrepA (Z.symm F) hf (Z.symm Ψ)
    · have hh : Z.symm H ∈ tgSpace Γ μG B := by
        rw [mem_tgSpace_iff_groupZakTransform_mem_mgSpace]
        change Z (Z.symm H) ∈ _
        rw [Z.apply_symm_apply H]
        exact hH
      have hinnerH : ⟪H, Ψ⟫_ℂ = ⟪Z.symm H, Z.symm Ψ⟫_ℂ :=
        calc ⟪H, Ψ⟫_ℂ = ⟪Z (Z.symm H), Z (Z.symm Ψ)⟫_ℂ := by
                rw [Z.apply_symm_apply H, Z.apply_symm_apply Ψ]
          _ = ⟪Z.symm H, Z.symm Ψ⟫_ℂ := Z.inner_map_map _ _
      have hinner1 : ∀ p : Γ × Fin r,
          ⟪H, mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun i ↦ Z (f' i)) p⟫_ℂ =
            ⟪Z.symm H, tgSystem Γ μG f' p⟫_ℂ := fun p ↦
        calc ⟪H, mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
                (fun i ↦ Z (f' i)) p⟫_ℂ
              = ⟪Z (Z.symm H), Z (tgSystem Γ μG f' p)⟫_ℂ := by
                  rw [Z.apply_symm_apply H, groupZakTransform_tgSystem]
            _ = ⟪Z.symm H, tgSystem Γ μG f' p⟫_ℂ := Z.inner_map_map _ _
      have hinner2 : ∀ p : Γ × Fin r,
          ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
            (fun i ↦ Z (g' i)) p, Ψ⟫_ℂ =
            ⟪tgSystem Γ μG g' p, Z.symm Ψ⟫_ℂ := fun p ↦
        calc ⟪mgSystem (fun γ : Γ ↦ PontryaginDual.dualEvalLp γ)
                (fun i ↦ Z (g' i)) p, Ψ⟫_ℂ
              = ⟪Z (tgSystem Γ μG g' p), Z (Z.symm Ψ)⟫_ℂ := by
                  rw [groupZakTransform_tgSystem, Z.apply_symm_apply Ψ]
            _ = ⟪tgSystem Γ μG g' p, Z.symm Ψ⟫_ℂ := Z.inner_map_map _ _
      simp_rw [hinnerH, hinner1, hinner2]
      exact hrepB (Z.symm H) hh (Z.symm Ψ)

/-- Global equivalence between existence of an oblique TG-dual pair generating `𝒮^Γ(A)` and
`𝒮^Γ(B)` and strict positivity of both global infimum cosine angles. -/
theorem thm_4_1_i_iff_ii {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ObliqueTGDualExists Γ μG A B ↔
      0 < (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) ∧
        0 < (tgSpace Γ μG B).infCosineAngle (tgSpace Γ μG A) := by
  let _ : MeasurableSpace (PontryaginDual Γ) := borel (PontryaginDual Γ)
  have _ : BorelSpace (PontryaginDual Γ) := ⟨rfl⟩
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  rw [obliqueTGDualExists_iff_obliqueMGDualExists, infCosineAngle_tgSpace,
    infCosineAngle_tgSpace]
  exact thm_1_3_i_iff_ii isParsevalDetermining_dualEvalLp
    (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j))

/-- Existence of a global oblique TG-dual pair implies existence of a.e. Zak-fiberwise local
reproducing frames. -/
theorem thm_4_1_i_to_iii {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ObliqueTGDualExists Γ μG A B → ZakLocalFramesReproducingExists Γ μG A B := by
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  rw [obliqueTGDualExists_iff_obliqueMGDualExists,
    zakLocalFramesReproducingExists_iff_localFramesReproducingExists]
  exact thm_1_3_i_to_iii isParsevalDetermining_dualEvalLp
    (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j))

/-- Global strict positivity of both infimum cosine angles of `tgSpace` implies a.e. strict
positivity of both Zak range-function infimum cosine angles. -/
theorem thm_4_1_ii_to_iv {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    (0 < (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) ∧
        0 < (tgSpace Γ μG B).infCosineAngle (tgSpace Γ μG A)) →
      ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        0 < (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
          0 < (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α) := by
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  rw [infCosineAngle_tgSpace, infCosineAngle_tgSpace]
  simpa only [zakRangeFunction_apply] using
    thm_1_3_ii_to_iv isParsevalDetermining_dualEvalLp
      (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j))

/-- Existence of a.e. Zak-fiberwise local reproducing frames implies a.e. strict positivity of
both Zak range-function infimum cosine angles. -/
theorem thm_4_1_iii_to_iv {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    ZakLocalFramesReproducingExists Γ μG A B →
      ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        0 < (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
          0 < (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α) := by
  rw [zakLocalFramesReproducingExists_iff_localFramesReproducingExists]
  simpa only [zakRangeFunction_apply] using
    thm_1_3_iii_to_iv
      (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j))

/-- Repaired four-way equivalence for oblique TG-duals on locally compact groups: existence of
a global oblique TG-dual pair, global strict positivity of both infimum cosine angles,
existence of uniform-bound Zak-fiberwise local reproducing frames, and uniform a.e. strict
positivity of both Zak range-function infimum cosine angles are equivalent. -/
theorem thm_4_1_repaired_tfae {ι κ : Type*} (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant]
    [Finite ι] [Finite κ] (A : ι → Lp ℂ 2 μG) (B : κ → Lp ℂ 2 μG) :
    [ObliqueTGDualExists Γ μG A B,
     0 < (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) ∧
       0 < (tgSpace Γ μG B).infCosineAngle (tgSpace Γ μG A),
     ZakUniformLocalFramesReproducingExists Γ μG A B,
     ∃ δ > 0, ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
       δ ≤ (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
         δ ≤ (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α)].TFAE := by
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  have _ : Countable Γ := countable_discrete_subgroup Γ
  have hbase := thm_1_3_repaired_tfae isParsevalDetermining_dualEvalLp
    (fun i ↦ groupZakTransform Γ μG (A i)) (fun j ↦ groupZakTransform Γ μG (B j))
  have h12 : ObliqueTGDualExists Γ μG A B ↔
      (0 < (tgSpace Γ μG A).infCosineAngle (tgSpace Γ μG B) ∧
        0 < (tgSpace Γ μG B).infCosineAngle (tgSpace Γ μG A)) := by
    rw [obliqueTGDualExists_iff_obliqueMGDualExists, infCosineAngle_tgSpace,
      infCosineAngle_tgSpace]
    exact hbase.out 1 2
  have h13 : ObliqueTGDualExists Γ μG A B ↔ ZakUniformLocalFramesReproducingExists Γ μG A B := by
    rw [obliqueTGDualExists_iff_obliqueMGDualExists,
      zakUniformLocalFramesReproducingExists_iff_uniformLocalFramesReproducingExists]
    exact hbase.out 1 3
  have h14 : ObliqueTGDualExists Γ μG A B ↔
      (∃ δ > 0, ∀ᵐ α ∂TauCeti.haarProb (PontryaginDual Γ),
        δ ≤ (zakRangeFunction Γ μG A α).infCosineAngle (zakRangeFunction Γ μG B α) ∧
          δ ≤ (zakRangeFunction Γ μG B α).infCosineAngle (zakRangeFunction Γ μG A α)) := by
    rw [obliqueTGDualExists_iff_obliqueMGDualExists]
    simp only [zakRangeFunction_apply]
    exact hbase.out 1 4
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_finish

end Theorem41

end Papers.arxiv_2301_07448
