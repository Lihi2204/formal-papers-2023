module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_01354.LatticeAction

/-!
# Eigenvalue Parameter Sets `𝒜_λ`, Base Projection `Λ`, Critical Value `λ₀`, and Remarks 3.8–3.9

This module formalizes the parameter sets `𝒜_λ` and `𝒜_I`, the base projection `Λ : ℝ^d → ℝ`,
the critical threshold `λ₀ = sup_{α ∈ ℝ^d} Λ(α)`, and Remarks 3.8 and 3.9 from Section 3.2 of
Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*,
`arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `WeightedDigraph.charParamSetLambda`, `WeightedDigraph.charParamSetUnion`: character parameter
  sets `𝒜_λ = ρ(ℳ_λ)` and `𝒜_I = ⋃_{λ' ∈ I} 𝒜_{λ'}`.
* `WeightedDigraph.lambdaMap`, `WeightedDigraph.lambdaZero`: base projection `Λ(α)` and critical
  threshold `λ₀ = sup_{α ∈ ℝ^d} Λ(α)`.
* `WeightedDigraph.lambdaMap_eq_maxDeg_sub_perronRoot`,
  `WeightedDigraph.charParamSetLambda_eq_preimage`, `WeightedDigraph.charParamSetUnion_eq_preimage`,
  `WeightedDigraph.lambdaZero_eq_sSup_nonempty`: Perron–Frobenius formula for `Λ`, level-set
  identities, and finiteness of `λ₀`.
* `WeightedDigraph.multNormPosHarmonicClosureLambda_nonempty_iff`,
  `WeightedDigraph.lambdaZero_eq_sSup_posHarmonic`,
  `WeightedDigraph.lambdaZero_eq_maxDeg_sub_sInf`,
  `WeightedDigraph.maxDeg_sub_perronRoot_le_lambdaZero`: Remarks 3.8 and 3.9.

## Source correspondence

* Definitions of `𝒜_λ`, `𝒜_I`, `Λ`, and `λ₀` (`main.tex` lines 775–783):
  `WeightedDigraph.charParamSetLambda`, `WeightedDigraph.charParamSetUnion`,
  `WeightedDigraph.lambdaMap`, `WeightedDigraph.lambdaZero`.
* Remark 3.8 (`main.tex` lines 807–809) & Remark 3.9 (`main.tex` lines 811–817):
  `WeightedDigraph.multNormPosHarmonicClosureLambda_nonempty_iff`,
  `WeightedDigraph.lambdaZero_eq_sSup_posHarmonic`,
  `WeightedDigraph.lambdaZero_eq_maxDeg_sub_sInf`,
  `WeightedDigraph.maxDeg_sub_perronRoot_le_lambdaZero`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology

namespace WeightedDigraph

section EigenvalueParametrization

variable {X : Type*}

/-- Parameter slice `𝒜_λ := ρ(ℳ_λ) ⊆ ℝ^d` (`main.tex` line 776). -/
noncomputable def charParamSetLambda (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (l : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  W.rhoMap d x₀ '' {f | f.1 ∈ W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l}

/-- Parameter union `𝒜_I := ⋃_{λ' ∈ I} 𝒜_{λ'} = ρ(ℳ_I)` (`main.tex` line 776). -/
noncomputable def charParamSetUnion (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ l ∈ I, W.charParamSetLambda d x₀ l

@[simp]
theorem mem_charParamSetLambda_iff (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (l : ℝ) {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ W.charParamSetLambda d x₀ l ↔
      ∃ f : W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ,
        f.1 ∈ W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l ∧
        W.rhoMap d x₀ f = α :=
  Iff.rfl

@[simp]
theorem mem_charParamSetUnion_iff (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) {α : EuclideanSpace ℝ (Fin d)} :
    α ∈ W.charParamSetUnion d x₀ I ↔ ∃ l ∈ I, α ∈ W.charParamSetLambda d x₀ l := by
  simp only [charParamSetUnion, Set.mem_iUnion, exists_prop]

theorem charParamSetUnion_eq_image (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (I : Set ℝ) :
    W.charParamSetUnion d x₀ I =
      W.rhoMap d x₀ ''
        {f | f.1 ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ I} := by
  ext α
  simp only [mem_charParamSetUnion_iff, mem_charParamSetLambda_iff, Set.mem_image,
    Set.mem_ofPred_eq, mem_multNormPosHarmonicClosureUnion_iff]
  exact ⟨fun ⟨l, hlI, f, hfl, hρ⟩ ↦ ⟨f, ⟨l, hlI, hfl⟩, hρ⟩,
    fun ⟨f, ⟨l, hlI, hfl⟩, hρ⟩ ↦ ⟨l, hlI, f, hfl, hρ⟩⟩

/-- Base projection map `Λ : ℝ^d → ℝ` sending `α ∈ 𝒜_λ` to `λ` (`main.tex` line 778). -/
noncomputable def lambdaMap (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) (α : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {l : ℝ | α ∈ W.charParamSetLambda d x₀ l}

/-- Critical threshold `λ₀ := sup_{α ∈ ℝ^d} Λ(α)` (`main.tex` line 781). -/
noncomputable def lambdaZero (d : ℕ) [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (x₀ : X) : ℝ :=
  sSup (Set.range (W.lambdaMap d x₀))

/-- Exact Perron–Frobenius representation `Λ(α) = max_{v ∈ V} deg(v) - θ(α)` (`main.tex` line
780) on any fundamental domain `V` containing `x₀`. -/
theorem lambdaMap_eq_maxDeg_sub_perronRoot {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    {x₀ : X} (hx₀V : x₀ ∈ V) (α : EuclideanSpace ℝ (Fin d)) :
    let hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
    W.lambdaMap d x₀ α =
      V.sup' hV_ne W.deg - Matrix.perronRoot (W.perronMatrix d V hV_ne α) := by
  intro hV_ne
  let l₀ := V.sup' hV_ne W.deg - Matrix.perronRoot (W.perronMatrix d V hV_ne α)
  obtain ⟨_, f₀, -, -, -, hρ₀, hf₀_l₀, -⟩ :=
    W.exists_inv_rhoMap_formula hLF hconn hW hfree hV hx₀V α
  have hset_eq : {l : ℝ | α ∈ W.charParamSetLambda d x₀ l} = {l₀} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf_l, hρ⟩
      have hf_eq : f = f₀ :=
        W.injective_rhoMap hLF hconn hcocomp x₀ (hρ.trans hρ₀.symm)
      subst hf_eq
      exact W.eq_of_mem_multNormPosHarmonicClosureLambda_of_isLocallyFinite hLF hf_l hf₀_l₀
    · rintro rfl
      exact ⟨f₀, hf₀_l₀, hρ₀⟩
  rw [lambdaMap, hset_eq, csSup_singleton]

theorem mem_charParamSetLambda_iff_lambdaMap_eq {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) (α : EuclideanSpace ℝ (Fin d)) :
    α ∈ W.charParamSetLambda d x₀ l ↔ W.lambdaMap d x₀ α = l := by
  obtain ⟨V, hV, hx₀V⟩ := exists_finset_isFundamentalDomain_mem hcocomp x₀
  have hΛ := W.lambdaMap_eq_maxDeg_sub_perronRoot hLF hconn hcocomp hW hfree hV hx₀V α
  obtain ⟨_, f₀, -, -, -, hρ₀, hf₀_l₀, -⟩ :=
    W.exists_inv_rhoMap_formula hLF hconn hW hfree hV hx₀V α
  constructor
  · rintro ⟨f, hf_l, hρ⟩
    have hf_eq : f = f₀ := W.injective_rhoMap hLF hconn hcocomp x₀ (hρ.trans hρ₀.symm)
    subst hf_eq
    have hl_eq := W.eq_of_mem_multNormPosHarmonicClosureLambda_of_isLocallyFinite hLF hf_l hf₀_l₀
    exact hΛ.trans hl_eq.symm
  · rintro rfl
    rw [hΛ]
    exact ⟨f₀, hf₀_l₀, hρ₀⟩

theorem charParamSetLambda_eq_preimage {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (l : ℝ) :
    W.charParamSetLambda d x₀ l = W.lambdaMap d x₀ ⁻¹' {l} := by
  ext α
  exact W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l α

theorem charParamSetUnion_eq_preimage {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (I : Set ℝ) :
    W.charParamSetUnion d x₀ I = W.lambdaMap d x₀ ⁻¹' I := by
  ext α
  simp [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀]

theorem bddAbove_range_lambdaMap {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    BddAbove (Set.range (W.lambdaMap d x₀)) := by
  obtain ⟨V, hV, hx₀V⟩ := exists_finset_isFundamentalDomain_mem hcocomp x₀
  have hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
  refine ⟨V.sup' hV_ne W.deg, ?_⟩
  rintro _ ⟨α, rfl⟩
  rw [W.lambdaMap_eq_maxDeg_sub_perronRoot hLF hconn hcocomp hW hfree hV hx₀V α]
  linarith [Matrix.perronRoot_nonneg (W.perronMatrix d V hV_ne α)]

theorem lambdaMap_le_lambdaZero {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) (α : EuclideanSpace ℝ (Fin d)) :
    W.lambdaMap d x₀ α ≤ W.lambdaZero d x₀ :=
  le_csSup (W.bddAbove_range_lambdaMap hLF hconn hcocomp hW hfree x₀) ⟨α, rfl⟩

theorem charParamSetLambda_eq_empty_of_gt {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) {l : ℝ} (hl : W.lambdaZero d x₀ < l) :
    W.charParamSetLambda d x₀ l = ∅ := by
  ext α
  simp only [W.mem_charParamSetLambda_iff_lambdaMap_eq hLF hconn hcocomp hW hfree x₀ l α,
    Set.mem_empty_iff_false, iff_false]
  intro h_eq
  linarith [W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α]

theorem multNormPosHarmonicClosureLambda_eq_empty_of_gt {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    (x₀ : X) {l : ℝ} (hl : W.lambdaZero d x₀ < l) :
    W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l = ∅ := by
  ext fn
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hfn
  have hu : fn ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ :=
    (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mpr ⟨l, trivial, hfn⟩
  have hmem : W.rhoMap d x₀ ⟨fn, hu⟩ ∈ W.charParamSetLambda d x₀ l := ⟨⟨fn, hu⟩, hfn, rfl⟩
  rw [W.charParamSetLambda_eq_empty_of_gt hLF hconn hcocomp hW hfree x₀ hl] at hmem
  exact hmem

/-- Identities `λ₀ = sup {λ | 𝒜_λ ≠ ∅} = sup {λ | ℳ_λ ≠ ∅}` (`main.tex` line 781). -/
theorem lambdaZero_eq_sSup_nonempty {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    W.lambdaZero d x₀ = sSup {l : ℝ | (W.charParamSetLambda d x₀ l).Nonempty} ∧
      W.lambdaZero d x₀ =
        sSup {l : ℝ |
          (W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l).Nonempty} := by
  have hset₁ : Set.range (W.lambdaMap d x₀) =
      {l : ℝ | (W.charParamSetLambda d x₀ l).Nonempty} := by
    ext l
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨α, (W.mem_charParamSetLambda_iff_lambdaMap_eq
        hLF hconn hcocomp hW hfree x₀ _ α).mpr rfl⟩
    · rintro ⟨α, hα⟩
      exact ⟨α, (W.mem_charParamSetLambda_iff_lambdaMap_eq
        hLF hconn hcocomp hW hfree x₀ l α).mp hα⟩
  have hset₂ : {l : ℝ | (W.charParamSetLambda d x₀ l).Nonempty} =
      {l : ℝ |
        (W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l).Nonempty} := by
    ext l
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, f, hfl, rfl⟩
      exact ⟨f.1, hfl⟩
    · rintro ⟨fn, hfn⟩
      have hu : fn ∈ W.multNormPosHarmonicClosureUnion (Multiplicative (Fin d → ℤ)) x₀ Set.univ :=
        (W.mem_multNormPosHarmonicClosureUnion_iff _ x₀ Set.univ).mpr ⟨l, trivial, hfn⟩
      exact ⟨W.rhoMap d x₀ ⟨fn, hu⟩, ⟨fn, hu⟩, hfn, rfl⟩
  exact ⟨by rw [lambdaZero, hset₁], by rw [lambdaZero, hset₁, hset₂]⟩

/-- **Remark 3.8 (equivalences)** (`main.tex` line 808): `ℳ_λ ≠ ∅ ↔ 𝒦_λ ≠ ∅ ↔ ℋ⁺_λ ≠ ∅`. -/
theorem multNormPosHarmonicClosureLambda_nonempty_iff [Countable X] {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hG : W.IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ)))) (x₀ : X) (l : ℝ) :
    ((W.multNormPosHarmonicClosureLambda (Multiplicative (Fin d → ℤ)) x₀ l).Nonempty ↔
        (W.normPosHarmonicClosureLambda x₀ l).Nonempty) ∧
      ((W.normPosHarmonicClosureLambda x₀ l).Nonempty ↔ (W.posHarmonicSetLambda l).Nonempty) := by
  have : Group.IsNilpotent (Multiplicative (Fin d → ℤ)) := isNilpotent_multiplicative_pi d
  have hLF_l : (W.subPotential l).IsLocallyFinite := (W.isLocallyFinite_subPotential l).mpr hLF
  have hconn_l : (W.subPotential l).IsConnected := (W.isConnected_subPotential l).mpr hconn
  have hG_l : (W.subPotential l).IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))) :=
    W.isOpInvariant_subPotential hG l
  constructor
  · rw [W.multNormPosHarmonicClosureLambda_def (Multiplicative (Fin d → ℤ)),
      W.normPosHarmonicClosureLambda_def]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, (((W.subPotential l).mem_multNormPosHarmonicClosure_iff
        (Multiplicative (Fin d → ℤ)) x₀).mp hf).1⟩
    · rintro ⟨f, hf⟩
      have hf_pos : f ∈ (W.subPotential l).posHarmonicSet := by
        rw [(W.subPotential l).normPosHarmonicClosure_eq_posHarmonicSetOne hLF_l x₀,
          (W.subPotential l).mem_posHarmonicSetOne_iff x₀] at hf
        exact hf.1
      obtain ⟨μ, hμ_prob, hμ_supp, -, -⟩ :=
        (W.subPotential l).choquet_posHarmonic_representation hconn_l hcocomp hG_l x₀ hf_pos
      have hne : {k : (W.subPotential l).normPosHarmonicClosure x₀ |
          k.1 ∈ ((W.subPotential l).normPosHarmonicClosure x₀).extremePoints ℝ ∧
          k.1 ∈ (W.subPotential l).harmonicSet ∧
          ∃ γ : Multiplicative (Fin d → ℤ) →* ℝ, IsMultiplicative k.1 γ}.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hμ_supp
        exact zero_ne_one hμ_supp
      rcases hne with ⟨k, hk⟩
      exact ⟨k.1, ((W.subPotential l).mem_multNormPosHarmonicClosure_iff
        (Multiplicative (Fin d → ℤ)) x₀).mpr ⟨k.2, hk.2.2⟩⟩
  · rw [W.normPosHarmonicClosureLambda_def, W.posHarmonicSetLambda_def,
      (W.subPotential l).normPosHarmonicClosure_eq_posHarmonicSetOne hLF_l x₀]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, ((W.subPotential l).mem_posHarmonicSetOne_iff x₀).mp hf |>.1⟩
    · rintro ⟨f, hf⟩
      have hx₀ : 0 < f x₀ := (W.subPotential l).pos_of_mem_posHarmonicSet hconn_l hf x₀
      exact ⟨(f x₀)⁻¹ • f, ((W.subPotential l).mem_posHarmonicSetOne_iff x₀).mpr
        ⟨(W.subPotential l).smul_mem_posHarmonicSet (inv_pos.mpr hx₀) hf,
          inv_mul_cancel₀ hx₀.ne'⟩⟩

/-- **Remark 3.8** (`main.tex` lines 807–809): `λ₀` is the supremum of all `λ ∈ ℝ` admitting
positive `λ`-harmonic functions (`ℋ⁺_λ ≠ ∅`). -/
theorem lambdaZero_eq_sSup_posHarmonic [Countable X] {d : ℕ}
    [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1) (x₀ : X) :
    W.lambdaZero d x₀ = sSup {l : ℝ | (W.posHarmonicSetLambda l).Nonempty} := by
  have hG : W.IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))) :=
    W.isOpInvariant_of_isGraphInvariant hW
  rw [(W.lambdaZero_eq_sSup_nonempty hLF hconn hcocomp hW hfree x₀).2]
  congr 1
  ext l
  have heqv := W.multNormPosHarmonicClosureLambda_nonempty_iff hLF hconn hcocomp hG x₀ l
  exact heqv.1.trans heqv.2

/-- **Remark 3.9** (`main.tex` lines 811–814): `λ₀ = max_{v ∈ V} deg(v) - inf_{α ∈ ℝ^d} θ(α)`. -/
theorem lambdaZero_eq_maxDeg_sub_sInf {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    {x₀ : X} (hx₀V : x₀ ∈ V) :
    let hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
    W.lambdaZero d x₀ =
      V.sup' hV_ne W.deg -
        sInf (Set.range fun α ↦ Matrix.perronRoot (W.perronMatrix d V hV_ne α)) := by
  intro hV_ne
  let M := V.sup' hV_ne W.deg
  let θ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun α ↦ Matrix.perronRoot (W.perronMatrix d V hV_ne α)
  have hΛ : W.lambdaMap d x₀ = fun α ↦ M - θ α :=
    funext fun α ↦ W.lambdaMap_eq_maxDeg_sub_perronRoot hLF hconn hcocomp hW hfree hV hx₀V α
  have hθ_bdd : BddBelow (Set.range θ) :=
    ⟨0, by rintro _ ⟨α, rfl⟩; exact Matrix.perronRoot_nonneg _⟩
  have hΛ_bdd : BddAbove (Set.range (W.lambdaMap d x₀)) :=
    W.bddAbove_range_lambdaMap hLF hconn hcocomp hW hfree x₀
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨W.lambdaMap d x₀ 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨α, rfl⟩
    rw [hΛ]
    have hle : sInf (Set.range θ) ≤ θ α := csInf_le hθ_bdd ⟨α, rfl⟩
    linarith
  · have hle_inf : M - W.lambdaZero d x₀ ≤ sInf (Set.range θ) := by
      refine le_csInf ⟨θ 0, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩
      have hle : M - θ α ≤ W.lambdaZero d x₀ := by
        rw [← congrFun hΛ α]
        exact le_csSup hΛ_bdd ⟨α, rfl⟩
      linarith
    linarith

/-- **Remark 3.9 (lower bound)** (`main.tex` lines 814–816): for every `α ∈ ℝ^d`,
`max_{v ∈ V} deg(v) - θ(α) ≤ λ₀`. -/
theorem maxDeg_sub_perronRoot_le_lambdaZero {d : ℕ} [MulAction (Multiplicative (Fin d → ℤ)) X]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction (Multiplicative (Fin d → ℤ)) X)
    (hW : W.IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin d → ℤ))))
    (hfree : ∀ (z : Multiplicative (Fin d → ℤ)) (x : X), z • x = x → z = 1)
    {V : Finset X} (hV : IsFundamentalDomain (Multiplicative (Fin d → ℤ)) (V : Set X))
    {x₀ : X} (hx₀V : x₀ ∈ V) (α : EuclideanSpace ℝ (Fin d)) :
    let hV_ne : V.Nonempty := ⟨x₀, hx₀V⟩
    V.sup' hV_ne W.deg - Matrix.perronRoot (W.perronMatrix d V hV_ne α) ≤ W.lambdaZero d x₀ := by
  intro hV_ne
  rw [← W.lambdaMap_eq_maxDeg_sub_perronRoot hLF hconn hcocomp hW hfree hV hx₀V α]
  exact W.lambdaMap_le_lambdaZero hLF hconn hcocomp hW hfree x₀ α

end EigenvalueParametrization

end WeightedDigraph

end Papers.arxiv_2305_01354
