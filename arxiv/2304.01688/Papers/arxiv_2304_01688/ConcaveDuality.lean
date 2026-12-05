module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ConcaveRobust
public import Papers.arxiv_2304_01688.ObjectiveReformulation

/-!
# $\Gamma$-Counterparts under Concave and Linear Objective Uncertainty

Fenchel-dualized reformulations for `Papers.arxiv_2304_01688.gammaCounterpart` when objective
terms are concave or linear in uncertain parameters over affine images of convex sets:

1. **General concave reformulation principle**: `gammaTermSup_le_iff_exists_concaveConjugate_le`,
   `gammaDeviation_le_iff_exists_concaveConjugate_le`, and intrinsic-interior specializations on
   `domA = U`.
2. **Concave Fenchel-dualized $\Gamma$-counterpart**: `concaveDualFeasible`,
   `concaveDualCounterpart`, `gammaCounterpart_eq_concaveDualCounterpart`, and `sInf` corollaries.
3. **Linear-uncertainty Fenchel-dualized $\Gamma$-counterpart**: `linearDualFeasible`,
   `linearDualCounterpart`, `gammaCounterpart_eq_linearDualCounterpart`,
   `sInf_gammaCounterpart_eq_sInf_linearDual`,
   `gammaCounterpart_eq_linearDualCounterpart_of_eqOn`, and
   `sInf_gammaCounterpart_eq_sInf_linearDual_of_eqOn`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`:

- `\label{Ass:General}`, `\label{Ineq:GeneralPrinciple}`
  (lines 207--260).
- `\label{Prop:FenchelGammaCounterpart}`, `\label{Prob:FenchelGammaCounterpart}`
  (lines 264--307).
- `\label{Ass:GeneralLinear}`,
  `\label{Prob:FenchelGammaCounterpartLin}` (lines 712--760).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

open TauCeti (piDotPairing)
open VariationalAnalysis (concaveConjugate supportFun)

/-! ### Private pairing and intrinsic-interior helpers -/

section Helpers

private lemma ereal_sub_coe_le_coe_iff (a : EReal) (c r : ℝ) :
    a - (c : EReal) ≤ (r : EReal) ↔ a ≤ ((r + c : ℝ) : EReal) := by
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c)),
    EReal.coe_add]

private lemma piDotPairing_flip_injective (κ : Type*) [Fintype κ] :
    Function.Injective (TauCeti.piDotPairing κ).flip := by
  classical
  intro v₁ v₂ hv
  ext j
  have h := congrArg (fun f ↦ f (Pi.single j (1 : ℝ))) hv
  simpa [LinearMap.flip_apply, TauCeti.piDotPairing_apply, Pi.single_apply] using h

private lemma concaveOn_piDotPairing {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    ConcaveOn ℝ Set.univ (fun u ↦ TauCeti.piDotPairing κ u c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact le_of_eq (by ring)

private lemma mem_intrinsicInterior_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) : u ∈ intrinsicInterior ℝ (Set.univ : Set E) :=
  interior_subset_intrinsicInterior (by rw [interior_univ]; exact Set.mem_univ u)

private lemma supportFun_ne_bot_of_nonempty {μ : Type*} [Fintype μ] {Z : Set (μ → ℝ)}
    (hZ : Z.Nonempty) (w : μ → ℝ) :
    VariationalAnalysis.supportFun (TauCeti.piDotPairing μ) Z w ≠ ⊥ := by
  obtain ⟨ζ₀, hζ₀⟩ := hZ
  have hle : (TauCeti.piDotPairing μ ζ₀ w : EReal) ≤
      VariationalAnalysis.supportFun (TauCeti.piDotPairing μ) Z w :=
    VariationalAnalysis.le_supportFun (TauCeti.piDotPairing μ) hζ₀ w
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'

private lemma gammaCounterpart_congr_eqOn {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {X : Set α} {f g : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    (huBar : ∀ i, uBar i ∈ U i)
    (hfg : ∀ x ∈ X, ∀ i, ∀ u ∈ U i, f i x u = g i x u) (Γ : ℕ) :
    gammaCounterpart X f U uBar Γ = gammaCounterpart X g U uBar Γ := by
  classical
  rw [gammaCounterpart_apply, gammaCounterpart_apply]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ iSup_congr fun S ↦ iSup_congr fun _ ↦ ?_
  rw [gammaSubsetObj_apply, gammaSubsetObj_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gammaTermSup_apply, gammaTermSup_apply]
    exact iSup_congr fun u ↦ iSup_congr fun hu ↦ congrArg Real.toEReal (hfg x hx i u hu)
  · exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.toEReal (hfg x hx i (uBar i) (huBar i))

end Helpers

/-! ### Section 1: General concave reformulation principle -/

section GeneralPrinciple

variable {α κ μ : Type*} [Fintype κ] [Fintype μ]

/-- **General concave robust inequality reformulation**: for
`U = (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA` with convex `Z`, `f x` concave on `domA`, and
overlapping intrinsic interiors of `U` and `domA`, `gammaTermSup f U x ≤ (r : EReal)` holds if and
only if some dual multiplier `v : κ → ℝ` satisfies the Fenchel-conjugate inequality. -/
theorem gammaTermSup_le_iff_exists_concaveConjugate_le
    (f : α → (κ → ℝ) → ℝ) (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)} (uBar : κ → ℝ)
    {domA : Set (κ → ℝ)} (hZ : Convex ℝ Z) (hU_sub : (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA)
    {x : α} (hh : ConcaveOn ℝ domA (f x))
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty) (r : ℝ) :
    gammaTermSup f ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) x ≤ (r : EReal) ↔
      ∃ v : κ → ℝ, (piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) - concaveConjugate (piDotPairing κ) (f x) domA v ≤
        (r : EReal) := by
  rw [gammaTermSup_apply]
  exact VariationalAnalysis.pi_iSup_le_iff_exists_concaveConjugate_le A uBar hZ hU_sub hh hri r

/-- **Exact `\label{Ass:General}` specialization of
`gammaTermSup_le_iff_exists_concaveConjugate_le`** with `domA = U = (fun ζ ↦ uBar + A *ᵥ ζ) '' Z`
and relative-interior nominal point `uBar ∈ intrinsicInterior ℝ U`. -/
theorem gammaTermSup_le_iff_exists_concaveConjugate_le_of_mem_ri
    (f : α → (κ → ℝ) → ℝ) (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)} (uBar : κ → ℝ)
    (hZ : Convex ℝ Z) {x : α} (hh : ConcaveOn ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) (f x))
    (huBar_int : uBar ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z)) (r : ℝ) :
    gammaTermSup f ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) x ≤ (r : EReal) ↔
      ∃ v : κ → ℝ, (piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) -
        concaveConjugate (piDotPairing κ) (f x) ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) v ≤ (r : EReal) :=
  gammaTermSup_le_iff_exists_concaveConjugate_le f A uBar hZ Set.Subset.rfl hh
    ⟨uBar, huBar_int, huBar_int⟩ r

/-- **Shifted-deviation concave reformulation principle (`domA`-parametric form)**:
`gammaDeviation f U uBar x ≤ (r : EReal)` holds if and only if some `v : κ → ℝ` satisfies the
shifted Fenchel-conjugate inequality subtracting `f x uBar`. -/
theorem gammaDeviation_le_iff_exists_concaveConjugate_le
    (f : α → (κ → ℝ) → ℝ) (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)} (uBar : κ → ℝ)
    {domA : Set (κ → ℝ)} (hZ : Convex ℝ Z) (hU_sub : (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA)
    {x : α} (hh : ConcaveOn ℝ domA (f x))
    (hri : (intrinsicInterior ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) ∩
      intrinsicInterior ℝ domA).Nonempty) (r : ℝ) :
    gammaDeviation f ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) uBar x ≤ (r : EReal) ↔
      ∃ v : κ → ℝ, (piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) -
        concaveConjugate (piDotPairing κ) (f x) domA v - (f x uBar : EReal) ≤ (r : EReal) := by
  rw [gammaDeviation_apply, ereal_sub_coe_le_coe_iff]
  simp_rw [ereal_sub_coe_le_coe_iff]
  exact gammaTermSup_le_iff_exists_concaveConjugate_le f A uBar hZ hU_sub hh hri (r + f x uBar)

/-- **Exact `\label{Ass:General}` specialization of
`gammaDeviation_le_iff_exists_concaveConjugate_le`** with `domA = U = (fun ζ ↦ uBar + A *ᵥ ζ) '' Z`
and `uBar ∈ intrinsicInterior ℝ U`. -/
theorem gammaDeviation_le_iff_exists_concaveConjugate_le_of_mem_ri
    (f : α → (κ → ℝ) → ℝ) (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)} (uBar : κ → ℝ)
    (hZ : Convex ℝ Z) {x : α} (hh : ConcaveOn ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) (f x))
    (huBar_int : uBar ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z)) (r : ℝ) :
    gammaDeviation f ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) uBar x ≤ (r : EReal) ↔
      ∃ v : κ → ℝ, (piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) -
        concaveConjugate (piDotPairing κ) (f x) ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) v -
        (f x uBar : EReal) ≤ (r : EReal) :=
  gammaDeviation_le_iff_exists_concaveConjugate_le f A uBar hZ Set.Subset.rfl hh
    ⟨uBar, huBar_int, huBar_int⟩ r

end GeneralPrinciple

/-! ### Section 2: Concave Fenchel-dualized counterpart -/

section ConcaveDual

variable {ι α : Type*} {β γ : ι → Type*} [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

/-- Feasible set of the concave Fenchel-dualized $\Gamma$-counterpart
`\eqref{Prob:FenchelGammaCounterpart}`: tuples `(x, p, θ, v)` with `x ∈ X`, `p ≥ 0`, `θ ≥ 0`, and
`(uBar i)ᵀ (v i) + δ*((A i)ᵀ v i | Z i) - (f i x)_*(v i) - f i x (uBar i) ≤ p i + θ`. -/
def concaveDualFeasible (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    Set (α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ)) :=
  {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
    ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
      supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
      concaveConjugate (piDotPairing (β i)) (f i xpθv.1) (domA i) (xpθv.2.2.2 i) -
      (f i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal)}

lemma concaveDualFeasible_def (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) :
    concaveDualFeasible X f domA A Z uBar =
      {xpθv | xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
          concaveConjugate (piDotPairing (β i)) (f i xpθv.1) (domA i) (xpθv.2.2.2 i) -
          (f i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal)} := rfl

@[simp, grind =]
lemma mem_concaveDualFeasible_iff {X : Set α} {f : ∀ i, α → (β i → ℝ) → ℝ}
    {domA : ∀ i, Set (β i → ℝ)} {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)}
    {uBar : ∀ i, β i → ℝ} {xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ)} :
    xpθv ∈ concaveDualFeasible X f domA A Z uBar ↔
      xpθv.1 ∈ X ∧ (∀ i, 0 ≤ xpθv.2.1 i) ∧ 0 ≤ xpθv.2.2.1 ∧
        ∀ i, (piDotPairing (β i) (uBar i) (xpθv.2.2.2 i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ xpθv.2.2.2 i) -
          concaveConjugate (piDotPairing (β i)) (f i xpθv.1) (domA i) (xpθv.2.2.2 i) -
          (f i xpθv.1 (uBar i) : EReal) ≤ ((xpθv.2.1 i + xpθv.2.2.1 : ℝ) : EReal) := Iff.rfl

@[simp, grind =]
lemma concaveDualFeasible_empty (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    concaveDualFeasible (∅ : Set α) f domA A Z uBar = ∅ := by ext xpθv; simp

/-- Concave Fenchel-dualized $\Gamma$-counterpart optimal value
`\eqref{Prob:FenchelGammaCounterpart}` in `EReal`. -/
noncomputable def concaveDualCounterpart [Fintype ι] (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : EReal :=
  ⨅ xpθv ∈ concaveDualFeasible X f domA A Z uBar,
    (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, (f i xpθv.1 (uBar i) + xpθv.2.1 i) : ℝ) : EReal)

lemma concaveDualCounterpart_def [Fintype ι] (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) : concaveDualCounterpart X f domA A Z uBar = fun (Γ : ℕ) ↦
      ⨅ xpθv ∈ concaveDualFeasible X f domA A Z uBar,
        (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, (f i xpθv.1 (uBar i) + xpθv.2.1 i) : ℝ) : EReal) := rfl

@[grind =]
lemma concaveDualCounterpart_apply [Fintype ι] (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : concaveDualCounterpart X f domA A Z uBar Γ =
      ⨅ xpθv ∈ concaveDualFeasible X f domA A Z uBar,
        (((Γ : ℝ) * xpθv.2.2.1 + ∑ i : ι, (f i xpθv.1 (uBar i) + xpθv.2.1 i) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma concaveDualCounterpart_empty [Fintype ι] (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) :
    concaveDualCounterpart (∅ : Set α) f domA A Z uBar Γ = ⊤ := by
  simp [concaveDualCounterpart_apply]

private lemma mem_remodelFeasible_iff_exists_mem_concaveDualFeasible {X : Set α}
    {f : ∀ i, α → (β i → ℝ) → ℝ} {domA : ∀ i, Set (β i → ℝ)}
    {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)} {uBar : ∀ i, β i → ℝ}
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (f i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty) {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ remodelFeasible X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar ↔
      ∃ v : ∀ i, β i → ℝ,
        (xpθ.1, xpθ.2.1, xpθ.2.2, v) ∈ concaveDualFeasible X f domA A Z uBar := by
  rw [mem_remodelFeasible_iff]; simp only [mem_concaveDualFeasible_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx, hp, hθ, hdev⟩
    have hv_ex : ∀ i : ι, ∃ v_i : β i → ℝ,
        (piDotPairing (β i) (uBar i) v_i : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v_i) -
          concaveConjugate (piDotPairing (β i)) (f i xpθ.1) (domA i) v_i -
          (f i xpθ.1 (uBar i) : EReal) ≤ ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) :=
      fun i ↦ (gammaDeviation_le_iff_exists_concaveConjugate_le (f i) (A i) (uBar i)
        (hZ i) (hU_sub i) (hf xpθ.1 hx i) (hri i) (xpθ.2.1 i + xpθ.2.2)).mp (hdev i)
    choose v hv using hv_ex
    exact ⟨v, hx, hp, hθ, hv⟩
  · rintro ⟨v, hx, hp, hθ, hdual⟩
    exact ⟨hx, hp, hθ, fun i ↦ (gammaDeviation_le_iff_exists_concaveConjugate_le (f i) (A i)
      (uBar i) (hZ i) (hU_sub i) (hf xpθ.1 hx i) (hri i) (xpθ.2.1 i + xpθ.2.2)).mpr
      ⟨v i, hdual i⟩⟩

private lemma remodelCounterpart_eq_concaveDualCounterpart [Fintype ι]
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (f i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty) (Γ : ℕ) :
    remodelCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveDualCounterpart X f domA A Z uBar Γ := by
  rw [remodelCounterpart_apply, concaveDualCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun xpθv hxpθv ↦ iInf₂_le (xpθv.1, xpθv.2.1, xpθv.2.2.1) ?_
    exact (mem_remodelFeasible_iff_exists_mem_concaveDualFeasible hZ hU_sub hf hri).mpr
      ⟨xpθv.2.2.2, hxpθv⟩
  · refine le_iInf₂ fun xpθ hxpθ ↦ ?_
    obtain ⟨v, hv⟩ :=
      (mem_remodelFeasible_iff_exists_mem_concaveDualFeasible hZ hU_sub hf hri).mp hxpθ
    exact iInf₂_le (xpθ.1, xpθ.2.1, xpθ.2.2, v) hv

/-- **Concave Fenchel-dualized $\Gamma$-counterpart (`\label{Prop:FenchelGammaCounterpart}`,
`domA`-parametric form)**: for `1 ≤ Γ`, convex `Z i`, `U i ⊆ domA i`, `f i x` concave on
`domA i`, overlapping intrinsic interiors, and `uBar i ∈ U i`, `gammaCounterpart` equals
`concaveDualCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_concaveDualCounterpart [Fintype ι]
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (f i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveDualCounterpart X f domA A Z uBar Γ :=
  (gammaCounterpart_eq_remodelCounterpart X f _ uBar huBar hΓ).trans
    (remodelCounterpart_eq_concaveDualCounterpart X f domA A Z uBar hZ hU_sub hf hri Γ)

/-- **Exact `\label{Ass:General}` specialization of `gammaCounterpart_eq_concaveDualCounterpart`**
with `domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem gammaCounterpart_eq_concaveDualCounterpart_of_mem_ri [Fintype ι]
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (f i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveDualCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) A Z uBar Γ :=
  gammaCounterpart_eq_concaveDualCounterpart X f _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hf
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩) (fun i ↦ intrinsicInterior_subset (huBar_int i))
    hΓ

/-- Real-valued `sInf` corollary of `gammaCounterpart_eq_concaveDualCounterpart` (`domA`-parametric
form) when `X` is nonempty, term images are bounded above on `X`, and the robust objective is
bounded below on `X`. -/
theorem sInf_gammaCounterpart_eq_sInf_concaveDual [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (f i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)))
    (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ
        (fun i ↦ sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) -
          f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
      sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - f i x (uBar i))) '' X) =
      sInf ((fun xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ) ↦ (Γ : ℝ) * xpθv.2.2.1 +
        ∑ i : ι, (f i xpθv.1 (uBar i) + xpθv.2.1 i)) '' concaveDualFeasible X f domA A Z uBar) := by
  refine (sInf_gammaCounterpart_eq_sInf_remodel hX f _ uBar huBar hU_bdd Γ hbdd).trans
    (congrArg sInf ?_)
  ext r; constructor
  · rintro ⟨xpθ, hxpθ, rfl⟩
    obtain ⟨v, hv⟩ :=
      (mem_remodelFeasible_iff_exists_mem_concaveDualFeasible hZ hU_sub hf hri).mp hxpθ
    exact ⟨(xpθ.1, xpθ.2.1, xpθ.2.2, v), hv, rfl⟩
  · rintro ⟨xpθv, hxpθv, rfl⟩
    exact ⟨(xpθv.1, xpθv.2.1, xpθv.2.2.1),
      (mem_remodelFeasible_iff_exists_mem_concaveDualFeasible hZ hU_sub hf hri).mpr
        ⟨xpθv.2.2.2, hxpθv⟩, rfl⟩

/-- Exact `\label{Ass:General}` specialization of `sInf_gammaCounterpart_eq_sInf_concaveDual` with
`domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem sInf_gammaCounterpart_eq_sInf_concaveDual_of_mem_ri [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (f i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)))
    (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
      sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
      sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - f i x (uBar i))) '' X) =
      sInf ((fun xpθv : α × (ι → ℝ) × ℝ × (∀ i, β i → ℝ) ↦ (Γ : ℝ) * xpθv.2.2.1 +
        ∑ i : ι, (f i xpθv.1 (uBar i) + xpθv.2.1 i)) ''
        concaveDualFeasible X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) A Z uBar) :=
  sInf_gammaCounterpart_eq_sInf_concaveDual hX f _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hf
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩)
    (fun i ↦ intrinsicInterior_subset (huBar_int i)) hU_bdd Γ hbdd

end ConcaveDual

/-! ### Section 3: Linear-uncertainty Fenchel-dualized $\Gamma$-counterpart -/

section LinearDual

variable {ι α : Type*} {β γ : ι → Type*} [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

/-- Feasible set of the linear-uncertainty Fenchel-dualized $\Gamma$-counterpart
`\eqref{Prob:FenchelGammaCounterpartLin}`: triples `(x, p, θ)` with `x ∈ X`, `p ≥ 0`, `θ ≥ 0`, and
`δ*((A i)ᵀ (l x i) | Z i) ≤ p i + θ` for all `i : ι`. -/
def linearDualFeasible (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) : Set (α × (ι → ℝ) × ℝ) :=
  {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
    ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
      ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)}

lemma linearDualFeasible_def (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) :
    linearDualFeasible X l A Z =
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} := rfl

@[simp, grind =]
lemma mem_linearDualFeasible_iff {X : Set α} {l : α → ∀ i, β i → ℝ}
    {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)} {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ linearDualFeasible X l A Z ↔
      xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) := Iff.rfl

@[simp, grind =]
lemma linearDualFeasible_empty (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) : linearDualFeasible (∅ : Set α) l A Z = ∅ := by ext xpθ; simp

/-- Linear-uncertainty Fenchel-dualized $\Gamma$-counterpart optimal value
`\eqref{Prob:FenchelGammaCounterpartLin}` in `EReal`. -/
noncomputable def linearDualCounterpart [Fintype ι] (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : EReal :=
  ⨅ xpθ ∈ linearDualFeasible X l A Z,
    (((Γ : ℝ) * xpθ.2.2 + ∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i) : ℝ) :
      EReal)

lemma linearDualCounterpart_def [Fintype ι] (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    linearDualCounterpart X l A Z uBar = fun (Γ : ℕ) ↦
      ⨅ xpθ ∈ linearDualFeasible X l A Z,
        (((Γ : ℝ) * xpθ.2.2 +
          ∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i) : ℝ) : EReal) := rfl

@[grind =]
lemma linearDualCounterpart_apply [Fintype ι] (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) :
    linearDualCounterpart X l A Z uBar Γ =
      ⨅ xpθ ∈ linearDualFeasible X l A Z,
        (((Γ : ℝ) * xpθ.2.2 +
          ∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i) : ℝ) : EReal) := rfl

@[simp, grind =]
lemma linearDualCounterpart_empty [Fintype ι] (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : linearDualCounterpart (∅ : Set α) l A Z uBar Γ = ⊤ := by
  simp [linearDualCounterpart_apply]

private lemma pairing_add_sub_pairing (a : ℝ) (S : EReal) :
    (a : EReal) + S - (a : EReal) = S := by
  rw [sub_eq_add_neg, add_assoc, add_comm S, ← add_assoc, ← sub_eq_add_neg, ← EReal.coe_sub,
    sub_self, EReal.coe_zero, zero_add]

private lemma mem_linearDualFeasible_iff_exists_mem_concaveDualFeasible {X : Set α}
    {l : α → ∀ i, β i → ℝ} {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)}
    {uBar : ∀ i, β i → ℝ} (hZ_ne : ∀ i, (Z i).Nonempty) {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ linearDualFeasible X l A Z ↔
      ∃ v : ∀ i, β i → ℝ,
        (xpθ.1, xpθ.2.1, xpθ.2.2, v) ∈
          concaveDualFeasible X (fun i x u ↦ piDotPairing (β i) u (l x i))
            (fun _ ↦ Set.univ) A Z uBar := by
  rw [mem_linearDualFeasible_iff]; simp only [mem_concaveDualFeasible_iff]
  constructor
  · rintro ⟨hx, hp, hθ, hsupp⟩
    refine ⟨l xpθ.1, hx, hp, hθ, fun i ↦ ?_⟩
    have hconj := (VariationalAnalysis.concaveConjugate_linear_univ (piDotPairing (β i))
      (piDotPairing_flip_injective (β i)) (l xpθ.1 i) (l xpθ.1 i)).2
    rw [hconj, sub_zero, pairing_add_sub_pairing]; exact hsupp i
  · rintro ⟨v, hx, hp, hθ, hdual⟩
    refine ⟨hx, hp, hθ, fun i ↦ ?_⟩
    have hi := hdual i
    have hconj := VariationalAnalysis.concaveConjugate_linear_univ (piDotPairing (β i))
      (piDotPairing_flip_injective (β i)) (l xpθ.1 i) (v i)
    have hne_bot : concaveConjugate (piDotPairing (β i))
        (fun u ↦ piDotPairing (β i) u (l xpθ.1 i)) Set.univ (v i) ≠ ⊥ := by
      intro hbot; rw [hbot] at hi
      have hne1 : ((piDotPairing (β i) (uBar i) (v i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v i)) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, supportFun_ne_bot_of_nonempty (hZ_ne i) _⟩
      have htop1 : (piDotPairing (β i) (uBar i) (v i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v i) - ⊥ = ⊤ := by
        rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot hne1]
      rw [htop1, EReal.top_sub_coe, top_le_iff] at hi; exact EReal.coe_ne_top _ hi
    have hveq : v i = l xpθ.1 i := hconj.1.mp hne_bot
    rw [hveq, hconj.2, sub_zero, pairing_add_sub_pairing] at hi; exact hi

/-- **Linear-uncertainty Fenchel-dualized $\Gamma$-counterpart**:
for `f i x u = TauCeti.piDotPairing (β i) u (l x i)`, convex `Z i`,
`U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, `uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`,
`gammaCounterpart` equals `linearDualCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_linearDualCounterpart [Fintype ι]
    (X : Set α) (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X (fun i x u ↦ piDotPairing (β i) u (l x i))
        (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      linearDualCounterpart X l A Z uBar Γ := by
  have huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i :=
    fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hZ_ne : ∀ i, (Z i).Nonempty := fun i ↦ by obtain ⟨ζ, hζ, _⟩ := huBar i; exact ⟨ζ, hζ⟩
  have hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ Set.univ).Nonempty :=
    fun i ↦ ⟨uBar i, huBar_int i, mem_intrinsicInterior_univ (uBar i)⟩
  have hconc := gammaCounterpart_eq_concaveDualCounterpart X
    (fun i x u ↦ piDotPairing (β i) u (l x i)) (fun _ ↦ Set.univ) A Z uBar hZ
    (fun _ ↦ Set.subset_univ _) (fun x _ i ↦ concaveOn_piDotPairing (l x i)) hri huBar hΓ
  refine hconc.trans ?_
  rw [concaveDualCounterpart_apply, linearDualCounterpart_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun xpθ hxpθ ↦ ?_
    obtain ⟨v, hv⟩ := (mem_linearDualFeasible_iff_exists_mem_concaveDualFeasible hZ_ne).mp hxpθ
    exact iInf₂_le (xpθ.1, xpθ.2.1, xpθ.2.2, v) hv
  · refine le_iInf₂ fun xpθv hxpθv ↦ iInf₂_le (xpθv.1, xpθv.2.1, xpθv.2.2.1) ?_
    exact (mem_linearDualFeasible_iff_exists_mem_concaveDualFeasible hZ_ne).mpr ⟨xpθv.2.2.2, hxpθv⟩

/-- Real-valued `sInf` corollary of `gammaCounterpart_eq_linearDualCounterpart` when `X` is
nonempty, term images are bounded above on `X`, and the robust objective is bounded below on `X`. -/
theorem sInf_gammaCounterpart_eq_sInf_linearDual [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove ((fun u ↦ piDotPairing (β i) u (l x i)) ''
      ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ sSup ((fun u ↦ piDotPairing (β i) u (l x i)) ''
        ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - piDotPairing (β i) (uBar i) (l x i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦ sSup ((fun u ↦ piDotPairing (β i) u (l x i)) ''
        ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - piDotPairing (β i) (uBar i) (l x i))) '' X) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦ (Γ : ℝ) * xpθ.2.2 +
        ∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) ''
        linearDualFeasible X l A Z) := by
  have huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i :=
    fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hZ_ne : ∀ i, (Z i).Nonempty := fun i ↦ by obtain ⟨ζ, hζ, _⟩ := huBar i; exact ⟨ζ, hζ⟩
  have hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ Set.univ).Nonempty :=
    fun i ↦ ⟨uBar i, huBar_int i, mem_intrinsicInterior_univ (uBar i)⟩
  refine (sInf_gammaCounterpart_eq_sInf_concaveDual hX
    (fun i x u ↦ piDotPairing (β i) u (l x i)) (fun _ ↦ Set.univ) A Z uBar hZ
    (fun _ ↦ Set.subset_univ _) (fun x _ i ↦ concaveOn_piDotPairing (l x i)) hri huBar hU_bdd Γ
    hbdd).trans (congrArg sInf ?_)
  ext r; constructor
  · rintro ⟨xpθv, hxpθv, rfl⟩
    exact ⟨(xpθv.1, xpθv.2.1, xpθv.2.2.1),
      (mem_linearDualFeasible_iff_exists_mem_concaveDualFeasible hZ_ne).mpr ⟨xpθv.2.2.2, hxpθv⟩,
      rfl⟩
  · rintro ⟨xpθ, hxpθ, rfl⟩
    obtain ⟨v, hv⟩ := (mem_linearDualFeasible_iff_exists_mem_concaveDualFeasible hZ_ne).mp hxpθ
    exact ⟨(xpθ.1, xpθ.2.1, xpθ.2.2, v), hv, rfl⟩

/-- **Domain-restricted linear-uncertainty Fenchel-dualized $\Gamma$-counterpart**: for any `f`
agreeing with `TauCeti.piDotPairing (β i) u (l x i)` on
`u ∈ U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` for all `x ∈ X`, convex `Z i`,
`uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`, `gammaCounterpart` equals
`linearDualCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_linearDualCounterpart_of_eqOn [Fintype ι]
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hf_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i,
      f i x u = piDotPairing (β i) u (l x i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      linearDualCounterpart X l A Z uBar Γ :=
  (gammaCounterpart_congr_eqOn (fun i ↦ intrinsicInterior_subset (huBar_int i)) hf_eq Γ).trans
    (gammaCounterpart_eq_linearDualCounterpart X l A Z uBar hZ huBar_int hΓ)

/-- Real-valued `sInf` corollary of `gammaCounterpart_eq_linearDualCounterpart_of_eqOn` for an
arbitrary objective `f` agreeing with `TauCeti.piDotPairing (β i) u (l x i)` on
`U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` for all `x ∈ X`. -/
theorem sInf_gammaCounterpart_eq_sInf_linearDual_of_eqOn [Fintype ι]
    {X : Set α} (hX : X.Nonempty) (f : ∀ i, α → (β i → ℝ) → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hf_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i,
      f i x u = piDotPairing (β i) u (l x i))
    (hU_bdd : ∀ x ∈ X, ∀ i, BddAbove (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ (∑ i : ι, f i x (uBar i)) +
      Optimization.discreteBudgetMax Γ (fun i ↦
        sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - f i x (uBar i))) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
      sSup (f i x '' ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i)) - f i x (uBar i))) '' X) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦ (Γ : ℝ) * xpθ.2.2 +
        ∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) ''
        linearDualFeasible X l A Z) := by
  let U : ∀ i, Set (β i → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i
  have huBar : ∀ i, uBar i ∈ U i := fun i ↦ intrinsicInterior_subset (huBar_int i)
  have himg_eq : ∀ x ∈ X, ∀ i,
      f i x '' U i = (fun u ↦ piDotPairing (β i) u (l x i)) '' U i :=
    fun x hx i ↦ Set.image_congr (hf_eq x hx i)
  have hU_bdd_lin : ∀ x ∈ X, ∀ i,
      BddAbove ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) :=
    fun x hx i ↦ himg_eq x hx i ▸ hU_bdd x hx i
  have hset_eq :
      (fun x ↦ (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ (fun i ↦
        sSup (f i x '' U i) - f i x (uBar i))) '' X =
      (fun x ↦ (∑ i : ι, piDotPairing (β i) (uBar i) (l x i)) +
        Optimization.discreteBudgetMax Γ (fun i ↦
          sSup ((fun u ↦ piDotPairing (β i) u (l x i)) '' U i) -
            piDotPairing (β i) (uBar i) (l x i))) '' X :=
    Set.image_congr fun x hx ↦ by
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ hf_eq x hx i (uBar i) (huBar i)
      · exact congrArg (Optimization.discreteBudgetMax Γ)
          (funext fun i ↦ by rw [himg_eq x hx i, hf_eq x hx i (uBar i) (huBar i)])
  rw [hset_eq] at hbdd ⊢
  exact sInf_gammaCounterpart_eq_sInf_linearDual hX l A Z uBar hZ huBar_int hU_bdd_lin Γ hbdd

end LinearDual

end Papers.arxiv_2304_01688
