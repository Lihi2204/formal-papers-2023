module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v2), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13550.Lifting

/-!
# Reference-Independent Two-Marginal Optimal Transport Reduction (Corollary 4.2)

Formalizes Corollary 4.2 (*When two marginals are all you need*) of Terpin, Lanzetti, and Dörfler
(*Dynamic Programming in Probability Spaces via Optimal Transport*):

- When stage costs `g_k(x_k, u_k)` do not depend on intermediate references `y_k`, the
  probability-space cost-to-go `Papers.arxiv_2302_13550.probCostToGo` and optimal cost
  `Papers.arxiv_2302_13550.probOptimalCost` reduce to two-marginal optimal transport problems
  with transportation cost `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo` between the
  current state distribution `μ_k` and the terminal reference distribution `ρ_N`.
- An `ε₁`-optimal two-marginal feedback policy `u : X_k × R_N → U_k` combined with an `ε₂`-optimal
  two-marginal coupling `γ` produces an `(ε₁ + ε₂)`-optimal state-input plan
  `Papers.arxiv_2302_13550.liftedPlan u γ` (and `ε = 0` exact optimality).
- When `γ` is induced by a transport map `T : X_k → R_N`, the lifted plan simplifies to
  `Papers.arxiv_2302_13550.liftedMapPlan u T μ_k`.

## Main declarations

- `Papers.arxiv_2302_13550.twoMarginalDpaStepCost`,
  `Papers.arxiv_2302_13550.twoMarginalDpaStepCost_def`,
  `Papers.arxiv_2302_13550.twoMarginalDpaStepCost_apply`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_castSucc_eq_iInf_twoMarginalDpaStepCost`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_eq_groundCostToGo_tail`: one-step
  two-marginal Bellman objective and heterogeneous-reference ground DP equivalence.
- `Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost_tail`,
  `Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost_tail_of_measurable`,
  `Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost`,
  `Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost_of_measurable`,
  `Papers.arxiv_2302_13550.probOptimalCost_eq_twoMarginalTransportCost`,
  `Papers.arxiv_2302_13550.probOptimalCost_eq_twoMarginalTransportCost_of_measurable`,
  `Papers.arxiv_2302_13550.probOptimalCost_eq_twoMarginalTransportCost_const`: Corollary 4.2(i).
- `Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedPlan_le`,
  `Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedPlan_eq`,
  `Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedMapPlan_le`,
  `Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedMapPlan_eq`: Corollary 4.2(ii)–(iii).
- `Papers.arxiv_2302_13550.probOptimalCost_finOne_real_twoMarginal`,
  `Papers.arxiv_2302_13550.probCostToGo_finOne_real_twoMarginalLiftedMapPlan_eq`: non-vacuity
  witnesses on `ℝ`.

## Source correspondence

- `sections/3B_MainResult.tex`: Corollary 4.2(i)–(iii)
  (`\label{corollary:lifting:ot}`, `\eqref{equation:dp:originalspace}`,
  `\eqref{equation:corollary:lifting:ot}`, `\eqref{equation:corollary:lifting:ot:input}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2302_13550

namespace Papers.arxiv_2302_13550

/-! ### Two-marginal Bellman step cost and heterogeneous-reference bridge -/

section TwoMarginalStep

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}

/-- One-step two-marginal Bellman objective
`c_k(x_k, u_k, y_N) = g_k(x_k, u_k) + j_{k+1}(f_k(x_k, u_k), y_N)`. -/
def twoMarginalDpaStepCost {R : Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R → ℝ≥0∞)
    (k : Fin N) (x : X k.castSucc) (u : U k) (yN : R) : ℝ≥0∞ :=
  g k (x, u) + twoMarginalGroundCostToGo f g V k.succ (f k (x, u), yN)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.twoMarginalDpaStepCost`. -/
theorem twoMarginalDpaStepCost_def {R : Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R → ℝ≥0∞)
    (k : Fin N) (x : X k.castSucc) (u : U k) (yN : R) :
    twoMarginalDpaStepCost f g V k x u yN =
      g k (x, u) + twoMarginalGroundCostToGo f g V k.succ (f k (x, u), yN) := rfl

@[simp, grind =] theorem twoMarginalDpaStepCost_apply {R : Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R → ℝ≥0∞)
    (k : Fin N) (x : X k.castSucc) (u : U k) (yN : R) :
    twoMarginalDpaStepCost f g V k x u yN =
      g k (x, u) + twoMarginalGroundCostToGo f g V k.succ (f k (x, u), yN) := rfl

/-- `twoMarginalGroundCostToGo` at `k.castSucc` is the pointwise infimum of
`twoMarginalDpaStepCost` over `u : U k`. -/
theorem twoMarginalGroundCostToGo_castSucc_eq_iInf_twoMarginalDpaStepCost {R : Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R → ℝ≥0∞)
    (k : Fin N) (p : X k.castSucc × R) :
    twoMarginalGroundCostToGo f g V k.castSucc p =
      ⨅ u : U k, twoMarginalDpaStepCost f g V k p.1 u p.2 := by
  rw [twoMarginalGroundCostToGo_castSucc]; rfl

/-- When stage costs do not depend on intermediate references, `twoMarginalGroundCostToGo` equals
`groundCostToGo` even when the intermediate reference spaces `R k` vary with `k`. -/
theorem twoMarginalGroundCostToGo_eq_groundCostToGo_tail {R : Fin (N + 1) → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (k : Fin (N + 1)) (p : X k × (∀ t : TailIdx N k, R t.1)) :
    twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k (p.1, p.2 (tailLastIdx k)) =
      groundCostToGo f (fun j q ↦ g j q.1) V k p := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [twoMarginalGroundCostToGo_last, groundCostToGo_last]; rfl
  | cast j ih =>
    rw [twoMarginalGroundCostToGo_castSucc, groundCostToGo_castSucc]
    refine iInf_congr fun u ↦ congrArg (g j (p.1, u) + ·) ?_
    exact ih (f j (p.1, u), fun t ↦ p.2 (tailCastSucc t))

end TwoMarginalStep

/-! ### Private universe transfer and multi-marginal projection helpers -/

section Helpers

private lemma polishSpace_ulift (α : Type*) [TopologicalSpace α] [PolishSpace α] :
    PolishSpace (ULift α) :=
  Homeomorph.ulift.isClosedEmbedding.polishSpace

section ULiftCostToGo

universe u₁ u₂ u₃

private lemma twoMarginalGroundCostToGo_ulift {N : ℕ} {X : Fin (N + 1) → Type u₁}
    {U : Fin N → Type u₃} {R₀ : Type u₂}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞) (V : X (Fin.last N) × R₀ → ℝ≥0∞) :
    ∀ (k : Fin (N + 1)) (p : ULift.{u₂} (X k) × ULift.{u₁} R₀),
      twoMarginalGroundCostToGo (X := fun j ↦ ULift.{u₂} (X j)) (U := U) (R := ULift.{u₁} R₀)
        (fun j q ↦ ULift.up (f j (q.1.down, q.2)))
        (fun j q ↦ g j (q.1.down, q.2))
        (fun q ↦ V (q.1.down, q.2.down)) k p =
        twoMarginalGroundCostToGo f g V k (p.1.down, p.2.down) := by
  refine Fin.reverseInduction (fun _ ↦ by rw [twoMarginalGroundCostToGo_last,
    twoMarginalGroundCostToGo_last]) fun k ih p ↦ ?_
  rw [twoMarginalGroundCostToGo_castSucc, twoMarginalGroundCostToGo_castSucc]
  exact iInf_congr fun u ↦ congrArg (g k (p.1.down, u) + ·)
    (ih (ULift.up (f k (p.1.down, u)), p.2))

private lemma probCostToGo_ulift_eq {N : ℕ} {X : Fin (N + 1) → Type u₁}
    {R : Fin (N + 1) → Type u₂} {U : Fin N → Type u₃}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (R k)] [∀ k, MeasurableSpace (U k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
      (ρTail : ∀ t : TailIdx N k, Measure (R t.1)),
      probCostToGo (X := fun j ↦ ULift.{u₂} (X j)) (R := fun j ↦ ULift.{u₁} (R j)) (U := U)
        (fun j p ↦ ULift.up (f j (p.1.down, p.2)))
        (fun j q ↦ g j ((q.1.1.down, q.1.2), q.2.down))
        (fun q ↦ V (q.1.down, q.2.down))
        k (μ.map ULift.up) (fun t ↦ (ρTail t).map ULift.up) =
        probCostToGo f g V k μ ρTail := by
  let X' : Fin (N + 1) → Type (max u₁ u₂) := fun j ↦ ULift.{u₂} (X j)
  let R' : Fin (N + 1) → Type (max u₁ u₂) := fun j ↦ ULift.{u₁} (R j)
  let f' : ∀ j : Fin N, X' j.castSucc × U j → X' j.succ :=
    fun j p ↦ ULift.up (f j (p.1.down, p.2))
  let g' : ∀ j : Fin N, (X' j.castSucc × U j) × R' j.castSucc → ℝ≥0∞ :=
    fun j q ↦ g j ((q.1.1.down, q.1.2), q.2.down)
  let V' : X' (Fin.last N) × R' (Fin.last N) → ℝ≥0∞ := fun q ↦ V (q.1.down, q.2.down)
  have hf' : ∀ j, Measurable (f' j) := fun j ↦ MeasurableEquiv.ulift.symm.measurable.comp
    ((hf j).comp (MeasurableEquiv.ulift.measurable.prodMap measurable_id))
  refine Fin.reverseInduction ?_ ?_
  · intro μ _ ρTail
    rw [probCostToGo_last, probCostToGo_last]
    let eXN : X (Fin.last N) ≃ᵐ X' (Fin.last N) := MeasurableEquiv.ulift.symm
    let eRN : R (Fin.last N) ≃ᵐ R' (Fin.last N) := MeasurableEquiv.ulift.symm
    exact (@TauCeti.transportCost_comp_prodMap (X (Fin.last N)) (R (Fin.last N))
      (X' (Fin.last N)) (R' (Fin.last N)) _ _ _ _ eXN eRN V' μ
      (ρTail (tailHead (Fin.last N)))).symm
  · intro k ih μ _ ρTail
    let eX : X k.castSucc ≃ᵐ X' k.castSucc := MeasurableEquiv.ulift.symm
    let eR : R k.castSucc ≃ᵐ R' k.castSucc := MeasurableEquiv.ulift.symm
    let eLU : X k.castSucc × U k ≃ᵐ X' k.castSucc × U k := eX.prodCongr (MeasurableEquiv.refl _)
    rw [probCostToGo_castSucc, probCostToGo_castSucc]
    refine le_antisymm (le_iInf₂ fun lam hlam ↦ le_iInf fun hfst ↦ ?_)
      (le_iInf₂ fun lam' hlam' ↦ le_iInf fun hfst' ↦ ?_)
    · have : IsProbabilityMeasure lam := hlam
      let lam' := lam.map eLU
      have hlam'_prob : IsProbabilityMeasure lam' := inferInstance
      have hlam'_fst : lam'.fst = μ.map ULift.up := by
        dsimp only [lam']
        rw [Measure.fst, Measure.map_map measurable_fst eLU.measurable,
          show Prod.fst ∘ (eLU : X k.castSucc × U k → X' k.castSucc × U k) = eX ∘ Prod.fst
            from rfl, ← Measure.map_map eX.measurable measurable_fst, ← Measure.fst, hfst]; rfl
      have h1 : TauCeti.transportCost (g' k) lam' ((ρTail (tailHead k.castSucc)).map ULift.up) =
          TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) :=
        (@TauCeti.transportCost_comp_prodMap (X k.castSucc × U k) (R k.castSucc)
          (X' k.castSucc × U k) (R' k.castSucc) _ _ _ _ eLU eR (g' k) lam
          (ρTail (tailHead k.castSucc))).symm
      have hf_eq : lam'.map (f' k) = (lam.map (f k)).map ULift.up := by
        dsimp only [lam']
        rw [Measure.map_map (hf' k) eLU.measurable]
        change lam.map (MeasurableEquiv.ulift.symm ∘ f k) =
          (lam.map (f k)).map MeasurableEquiv.ulift.symm
        rw [← Measure.map_map MeasurableEquiv.ulift.symm.measurable (hf k)]
      have h2 :
          probCostToGo f' g' V' k.succ (lam'.map (f' k))
              (fun t ↦ (ρTail (tailCastSucc t)).map ULift.up) =
            probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)) := by
        rw [hf_eq]; exact ih (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))
      exact (iInf₂_le_of_le lam' hlam'_prob (iInf_le_of_le hlam'_fst le_rfl)).trans_eq
        (congrArg₂ (· + ·) h1 h2)
    · have : IsProbabilityMeasure lam' := hlam'
      let lam := lam'.map eLU.symm
      have hlam_prob : IsProbabilityMeasure lam := inferInstance
      have hlam_fst : lam.fst = μ := by
        dsimp only [lam]
        rw [Measure.fst, Measure.map_map measurable_fst eLU.symm.measurable,
          show Prod.fst ∘ (eLU.symm : X' k.castSucc × U k → X k.castSucc × U k) =
            eX.symm ∘ Prod.fst from rfl,
          ← Measure.map_map eX.symm.measurable measurable_fst, ← Measure.fst, hfst']
        change (μ.map eX).map eX.symm = μ
        rw [Measure.map_map eX.symm.measurable eX.measurable, eX.symm_comp_self, Measure.map_id]
      have hmap_back : lam.map eLU = lam' := by
        dsimp only [lam]
        rw [Measure.map_map eLU.measurable eLU.symm.measurable, eLU.self_comp_symm, Measure.map_id]
      have h1 : TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) =
          TauCeti.transportCost (g' k) lam' ((ρTail (tailHead k.castSucc)).map ULift.up) := by
        have hcomp := @TauCeti.transportCost_comp_prodMap (X k.castSucc × U k) (R k.castSucc)
          (X' k.castSucc × U k) (R' k.castSucc) _ _ _ _ eLU eR (g' k) lam
          (ρTail (tailHead k.castSucc))
        exact hcomp.trans (by rw [hmap_back]; rfl)
      have hf_eq : lam'.map (f' k) = (lam.map (f k)).map ULift.up := by
        rw [← hmap_back, Measure.map_map (hf' k) eLU.measurable]
        change lam.map (MeasurableEquiv.ulift.symm ∘ f k) =
          (lam.map (f k)).map MeasurableEquiv.ulift.symm
        rw [← Measure.map_map MeasurableEquiv.ulift.symm.measurable (hf k)]
      have h2 :
          probCostToGo f g V k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t)) =
            probCostToGo f' g' V' k.succ (lam'.map (f' k))
              (fun t ↦ (ρTail (tailCastSucc t)).map ULift.up) := by
        rw [hf_eq]; exact (ih (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))).symm
      exact (iInf₂_le_of_le lam hlam_prob (iInf_le_of_le hlam_fst le_rfl)).trans_eq
        (congrArg₂ (· + ·) h1 h2)

end ULiftCostToGo

section OptionProj

universe u₀ u

private def optionProjEquiv {ι : Type u₀} (t₀ : ι) [DecidableEq ι] (A : Type u) (B : ι → Type u)
    [MeasurableSpace A] [∀ t, MeasurableSpace (B t)] :
    (A × B t₀) × (∀ r : {t : ι // t ≠ t₀}, B r.1) ≃ᵐ
      (∀ j : Option ι, Option.elim' A B j) where
  toFun p
    | none => p.1.1
    | some t => if h : t = t₀ then h ▸ p.1.2 else p.2 ⟨t, h⟩
  invFun q := ((q none, q (some t₀)), fun r ↦ q (some r.1))
  left_inv p := Prod.ext (Prod.ext rfl (dite_eq_left rfl))
    (funext fun r ↦ dite_eq_right r.2)
  right_inv q := funext fun
    | none => rfl
    | some t => by
      by_cases h : t = t₀
      · subst h; exact dite_eq_left rfl
      · exact dite_eq_right h
  measurable_toFun := measurable_pi_iff.2 fun
    | none => measurable_fst.fst
    | some t => by
      by_cases h : t = t₀
      · subst h
        have hfn : (fun p : (A × B t) × (∀ r : {r : ι // r ≠ t}, B r.1) ↦
            dite (t = t) (fun heq ↦ heq ▸ p.1.2) (fun hne ↦ p.2 ⟨t, hne⟩)) =
            fun p ↦ p.1.2 := funext fun _ ↦ dite_eq_left rfl
        change Measurable (fun p : (A × B t) × (∀ r : {r : ι // r ≠ t}, B r.1) ↦
          dite (t = t) (fun heq ↦ heq ▸ p.1.2) (fun hne ↦ p.2 ⟨t, hne⟩))
        rw [hfn]; exact measurable_fst.snd
      · have hfn : (fun p : (A × B t₀) × (∀ r : {r : ι // r ≠ t₀}, B r.1) ↦
            if heq : t = t₀ then heq ▸ p.1.2 else p.2 ⟨t, heq⟩) =
            fun p ↦ (p.2 ⟨t, h⟩ : B t) := funext fun _ ↦ dite_eq_right h
        change Measurable (fun p : (A × B t₀) × (∀ r : {r : ι // r ≠ t₀}, B r.1) ↦
          if heq : t = t₀ then heq ▸ p.1.2 else p.2 ⟨t, heq⟩)
        rw [hfn]; exact (measurable_pi_apply (⟨t, h⟩ : {r : ι // r ≠ t₀})).comp measurable_snd
  measurable_invFun :=
    ((measurable_pi_apply none).prodMk (measurable_pi_apply (some t₀))).prodMk
      (measurable_pi_iff.2 fun r ↦ measurable_pi_apply (some r.1))

private lemma multiTransportCost_option_proj {ι : Type u₀} (t₀ : ι) [Finite ι]
    {A : Type u} {B : ι → Type u} [MeasurableSpace A] [∀ t, MeasurableSpace (B t)]
    (μ : Measure A) (ν : ∀ t : ι, Measure (B t)) [∀ t, IsProbabilityMeasure (ν t)]
    {c : A × B t₀ → ℝ≥0∞}
    (hc : ∀ π : Measure (A × B t₀), IsProbabilityMeasure π → AEMeasurable c π) :
    multiTransportCost (fun q : ∀ j : Option ι, Option.elim' A B j ↦ c (q none, q (some t₀)))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' A B j)) μ ν) =
      TauCeti.transportCost c μ (ν t₀) := by
  classical
  have := Fintype.ofFinite ι
  let Rest : Type u₀ := {t : ι // t ≠ t₀}
  let _ : Fintype Rest := Subtype.fintype _
  let E : (A × B t₀) × (∀ r : Rest, B r.1) ≃ᵐ (∀ j : Option ι, Option.elim' A B j) :=
    optionProjEquiv t₀ A B
  refine le_antisymm (TauCeti.le_transportCost fun π hπ ↦ ?_) (le_multiTransportCost fun σ hσ ↦ ?_)
  · have : IsProbabilityMeasure π := ⟨by rw [← Measure.snd_univ, hπ.snd_eq, measure_univ]⟩
    let M : Measure (∀ r : Rest, B r.1) := Measure.pi fun r ↦ ν r.1
    have : IsProbabilityMeasure M := inferInstance
    let γ : Measure (∀ j : Option ι, Option.elim' A B j) := (π.prod M).map E
    have hmc : TauCeti.Measure.IsMultiCoupling γ
        (Option.rec (motive := fun j ↦ Measure (Option.elim' A B j)) μ ν) := ⟨fun
      | none => (Measure.map_map (measurable_pi_apply none) E.measurable).trans <| by
          change (π.prod M).map (Prod.fst ∘ Prod.fst) = μ
          rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
            measure_univ, one_smul]
          exact hπ.fst_eq
      | some t => (Measure.map_map (measurable_pi_apply (some t)) E.measurable).trans <| by
          by_cases h : t = t₀
          · subst h
            have hcomp : (Function.eval (some t) ∘ (E : (A × B t) × (∀ r : Rest, B r.1) →
                ∀ j : Option ι, Option.elim' A B j)) = Prod.snd ∘ Prod.fst :=
              funext fun p ↦ dite_eq_left rfl
            rw [hcomp]
            change (π.prod M).map (Prod.snd ∘ Prod.fst) = ν t
            rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
              measure_univ, one_smul]
            exact hπ.snd_eq
          · have hcomp : (Function.eval (some t) ∘ (E : (A × B t₀) × (∀ r : Rest, B r.1) →
                ∀ j : Option ι, Option.elim' A B j)) = (Function.eval (⟨t, h⟩ : Rest)) ∘ Prod.snd :=
              funext fun p ↦ dite_eq_right h
            rw [hcomp]
            change (π.prod M).map ((Function.eval (⟨t, h⟩ : Rest)) ∘ Prod.snd) = ν t
            rw [← Measure.map_map (measurable_pi_apply (⟨t, h⟩ : Rest)) measurable_snd,
              Measure.map_snd_prod, measure_univ, one_smul]
            exact (MeasureTheory.measurePreserving_eval (fun r : Rest ↦ ν r.1)
              (⟨t, h⟩ : Rest)).map_eq⟩
    refine (multiTransportCost_le_lintegral hmc _).trans_eq ?_
    rw [lintegral_map_equiv (fun q ↦ c (q none, q (some t₀))) E]
    have heval : (fun p : (A × B t₀) × (∀ r : Rest, B r.1) ↦ c (E p none, E p (some t₀))) =
        fun p ↦ c p.1 := funext fun p ↦ congrArg c (Prod.ext rfl (dite_eq_left rfl))
    rw [heval]
    have hmap : (π.prod M).map Prod.fst = π := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hae : AEMeasurable c ((π.prod M).map Prod.fst) := by
      rw [hmap]; exact hc π inferInstance
    calc
      ∫⁻ p : (A × B t₀) × (∀ r : Rest, B r.1), c p.1 ∂(π.prod M)
          = ∫⁻ z, c z ∂((π.prod M).map Prod.fst) :=
            (lintegral_map' hae measurable_fst.aemeasurable).symm
      _ = ∫⁻ z, c z ∂π := by rw [hmap]
  · let proj : (∀ j : Option ι, Option.elim' A B j) → A × B t₀ := fun q ↦ (q none, q (some t₀))
    have hproj : Measurable proj :=
      (measurable_pi_apply none).prodMk (measurable_pi_apply (some t₀))
    have hcoup : TauCeti.IsCoupling (σ.map proj) μ (ν t₀) := ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hproj]; exact hσ.marginal_eq none, by
      rw [Measure.snd, Measure.map_map measurable_snd hproj]; exact hσ.marginal_eq (some t₀)⟩
    have : IsProbabilityMeasure (σ.map proj) :=
      ⟨by rw [← Measure.snd_univ, hcoup.snd_eq, measure_univ]⟩
    exact (TauCeti.transportCost_le_lintegral hcoup c).trans_eq
      (lintegral_map' (hc (σ.map proj) inferInstance) hproj.aemeasurable)

end OptionProj

end Helpers

/-! ### Corollary 4.2: Two-marginal optimal transport reduction -/

section CorollaryTwoMarginal

universe u₁ u₂ u₃

variable {N : ℕ} {X : Fin (N + 1) → Type u₁} {R : Fin (N + 1) → Type u₂} {U : Fin N → Type u₃}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
  {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
  {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}

/-- When stage costs `g_k(x_k, u_k)` do not depend on intermediate references, `probCostToGo` on
Polish Borel spaces reduces to the two-marginal optimal transport discrepancy with cost
`twoMarginalGroundCostToGo` between `μ k` and the terminal marginal `ρTail (tailLastIdx k)`. -/
theorem probCostToGo_eq_twoMarginalTransportCost_tail
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [hρ : ∀ t, IsProbabilityMeasure (ρTail t)] :
    probCostToGo f (fun j q ↦ g j q.1) V k μ ρTail =
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k)
        μ (ρTail (tailLastIdx k)) := by
  let X' : Fin (N + 1) → Type (max u₁ u₂) := fun j ↦ ULift.{u₂} (X j)
  let R' : Fin (N + 1) → Type (max u₁ u₂) := fun j ↦ ULift.{u₁} (R j)
  let _ (j : Fin (N + 1)) : PolishSpace (X' j) := polishSpace_ulift (X j)
  let _ (j : Fin (N + 1)) : PolishSpace (R' j) := polishSpace_ulift (R j)
  let f' : ∀ j : Fin N, X' j.castSucc × U j → X' j.succ :=
    fun j p ↦ ULift.up (f j (p.1.down, p.2))
  let g' : ∀ j : Fin N, X' j.castSucc × U j → ℝ≥0∞ := fun j q ↦ g j (q.1.down, q.2)
  let V' : X' (Fin.last N) × R' (Fin.last N) → ℝ≥0∞ := fun q ↦ V (q.1.down, q.2.down)
  have hf' : ∀ j, Measurable (f' j) := fun j ↦ MeasurableEquiv.ulift.symm.measurable.comp
    ((hf j).comp (MeasurableEquiv.ulift.measurable.prodMap measurable_id))
  have hg' : ∀ j, LowerSemiAnalytic (g' j) := fun j ↦ (hg j).comp_continuous
    ((Homeomorph.ulift.continuous.comp continuous_fst).prodMk continuous_snd)
  have hV' : LowerSemiAnalytic V' := hV.comp_continuous
    ((Homeomorph.ulift.continuous.comp continuous_fst).prodMk
      (Homeomorph.ulift.continuous.comp continuous_snd))
  have hprob : probCostToGo f (fun j q ↦ g j q.1) V k μ ρTail =
      probCostToGo f' (fun j q ↦ g' j q.1) V' k (μ.map ULift.up)
        (fun t ↦ (ρTail t).map ULift.up) :=
    (probCostToGo_ulift_eq hf (fun j q ↦ g j q.1) V k μ ρTail).symm
  have : IsProbabilityMeasure (μ.map ULift.up) := inferInstance
  let _ : ∀ t : TailIdx N k, IsProbabilityMeasure ((ρTail t).map ULift.up) :=
    fun _ ↦ inferInstance
  have hg'' : ∀ j, LowerSemiAnalytic (fun q : (X' j.castSucc × U j) × R' j.castSucc ↦ g' j q.1) :=
    fun j ↦ (hg' j).comp_continuous continuous_fst
  have hmulti := probCostToGo_eq_multiTransportCost hf' hg'' hV' k (μ.map ULift.up)
    (fun t ↦ (ρTail t).map ULift.up)
  have hcost_eq :
      (fun q : ∀ j : Option (TailIdx N k),
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j ↦
        groundCostToGo f' (fun j r ↦ g' j r.1) V' k (q none, fun t ↦ q (some t))) =
      fun q ↦ twoMarginalGroundCostToGo (R := R' (Fin.last N)) f' g' V' k
        (q none, q (some (tailLastIdx k))) := funext fun q ↦
    (twoMarginalGroundCostToGo_eq_groundCostToGo_tail f' g' V' k (q none, fun t ↦ q (some t))).symm
  have hae : ∀ π : Measure (X' k × R' (Fin.last N)), IsProbabilityMeasure π →
      AEMeasurable (twoMarginalGroundCostToGo (R := R' (Fin.last N)) f' g' V' k) π :=
    fun π _ ↦ aemeasurable_twoMarginalGroundCostToGo hf' hg' hV' k π
  have hproj := multiTransportCost_option_proj (tailLastIdx k) (μ.map ULift.up)
    (fun t : TailIdx N k ↦ (ρTail t).map ULift.up) hae
  let ρN : Measure (R (Fin.last N)) := ρTail (tailLastIdx k)
  let eXk : X k ≃ᵐ X' k := MeasurableEquiv.ulift.symm
  let eRN : R (Fin.last N) ≃ᵐ R' (Fin.last N) := MeasurableEquiv.ulift.symm
  have hcomp : TauCeti.transportCost (twoMarginalGroundCostToGo (R := R' (Fin.last N)) f' g' V' k)
      (μ.map ULift.up) (ρN.map ULift.up) =
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k) μ ρN := by
    have heq := (@TauCeti.transportCost_comp_prodMap (X k) (R (Fin.last N)) (X' k) (R' (Fin.last N))
      _ _ _ _ eXk eRN (twoMarginalGroundCostToGo (R := R' (Fin.last N)) f' g' V' k) μ ρN).symm
    refine heq.trans (congrArg (fun c ↦ TauCeti.transportCost c μ ρN) (funext fun p ↦ ?_))
    exact twoMarginalGroundCostToGo_ulift f g V k (ULift.up p.1, ULift.up p.2)
  exact hprob.trans (hmulti.trans ((congrArg (fun c ↦ multiTransportCost c _) hcost_eq).trans
    (hproj.trans hcomp)))

/-- Borel measurable version of
`Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost_tail`. -/
theorem probCostToGo_eq_twoMarginalTransportCost_tail_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [∀ t, IsProbabilityMeasure (ρTail t)] :
    probCostToGo f (fun j q ↦ g j q.1) V k μ ρTail =
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k)
        μ (ρTail (tailLastIdx k)) :=
  probCostToGo_eq_twoMarginalTransportCost_tail hf (fun j ↦ (hg j).lowerSemiAnalytic)
    hV.lowerSemiAnalytic k μ ρTail

/-- Constant target-space and target-measure specialization: when the reference space is a single
Polish Borel space `R₀` and every future reference marginal equals `ρN`, `probCostToGo` reduces to
the two-marginal transport cost `TauCeti.transportCost (twoMarginalGroundCostToGo f g V k) μ ρN`. -/
theorem probCostToGo_eq_twoMarginalTransportCost {R₀ : Type u₂}
    [TopologicalSpace R₀] [PolishSpace R₀] [MeasurableSpace R₀] [BorelSpace R₀]
    {V₀ : X (Fin.last N) × R₀ → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V₀)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρN : Measure R₀) [IsProbabilityMeasure ρN] :
    probCostToGo (R := fun _ ↦ R₀) f (fun j q ↦ g j q.1) V₀ k μ (fun _ ↦ ρN) =
      TauCeti.transportCost (twoMarginalGroundCostToGo f g V₀ k) μ ρN :=
  probCostToGo_eq_twoMarginalTransportCost_tail (R := fun _ ↦ R₀) hf hg hV k μ (fun _ ↦ ρN)

/-- Borel measurable version of
`Papers.arxiv_2302_13550.probCostToGo_eq_twoMarginalTransportCost`. -/
theorem probCostToGo_eq_twoMarginalTransportCost_of_measurable {R₀ : Type u₂}
    [TopologicalSpace R₀] [PolishSpace R₀] [MeasurableSpace R₀] [BorelSpace R₀]
    {V₀ : X (Fin.last N) × R₀ → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V₀)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρN : Measure R₀) [IsProbabilityMeasure ρN] :
    probCostToGo (R := fun _ ↦ R₀) f (fun j q ↦ g j q.1) V₀ k μ (fun _ ↦ ρN) =
      TauCeti.transportCost (twoMarginalGroundCostToGo f g V₀ k) μ ρN :=
  probCostToGo_eq_twoMarginalTransportCost hf (fun j ↦ (hg j).lowerSemiAnalytic)
    hV.lowerSemiAnalytic k μ ρN

/-- At stage `0`, `probOptimalCost` with reference-independent stage costs equals the two-marginal
optimal transport discrepancy between `μ₀` and `ρ (Fin.last N)`. -/
theorem probOptimalCost_eq_twoMarginalTransportCost
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [hρ : ∀ k, IsProbabilityMeasure (ρ k)] :
    probOptimalCost f (fun j q ↦ g j q.1) V μ₀ ρ =
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V 0)
        μ₀ (ρ (Fin.last N)) := by
  rw [probOptimalCost_eq_probCostToGo_zero]
  exact probCostToGo_eq_twoMarginalTransportCost_tail (hρ := fun t ↦ hρ t.1) hf hg hV 0 μ₀
    (fun t ↦ ρ t.1)

/-- Borel measurable version of
`Papers.arxiv_2302_13550.probOptimalCost_eq_twoMarginalTransportCost`. -/
theorem probOptimalCost_eq_twoMarginalTransportCost_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [∀ k, IsProbabilityMeasure (ρ k)] :
    probOptimalCost f (fun j q ↦ g j q.1) V μ₀ ρ =
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V 0)
        μ₀ (ρ (Fin.last N)) :=
  probOptimalCost_eq_twoMarginalTransportCost hf (fun j ↦ (hg j).lowerSemiAnalytic)
    hV.lowerSemiAnalytic μ₀ ρ

/-- Constant-reference specialization of
`Papers.arxiv_2302_13550.probOptimalCost_eq_twoMarginalTransportCost`. -/
theorem probOptimalCost_eq_twoMarginalTransportCost_const {R₀ : Type u₂}
    [TopologicalSpace R₀] [PolishSpace R₀] [MeasurableSpace R₀] [BorelSpace R₀]
    {V₀ : X (Fin.last N) × R₀ → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V₀)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀] (ρN : Measure R₀) [IsProbabilityMeasure ρN] :
    probOptimalCost (R := fun _ ↦ R₀) f (fun j q ↦ g j q.1) V₀ μ₀ (fun _ ↦ ρN) =
      TauCeti.transportCost (twoMarginalGroundCostToGo f g V₀ 0) μ₀ ρN :=
  probOptimalCost_eq_twoMarginalTransportCost (R := fun _ ↦ R₀) hf hg hV μ₀ (fun _ ↦ ρN)

/-- Combining an `ε₁`-optimal two-marginal ground selector `u : X k.castSucc × R (Fin.last N) → U k`
with an `ε₂`-optimal two-marginal coupling `γ` produces an `(ε₁ + ε₂)`-optimal state-input plan
`liftedPlan u γ`. -/
theorem probCostToGo_twoMarginalLiftedPlan_le
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)}
    [hρ : ∀ t, IsProbabilityMeasure (ρTail t)]
    {γ : Measure (X k.castSucc × R (Fin.last N))}
    (hγ_fst : γ.fst = μ) (hγ_snd : γ.snd = ρTail (tailLastIdx k.castSucc))
    {u : X k.castSucc × R (Fin.last N) → U k} (hu : AEMeasurable u γ) {ε₁ ε₂ : ℝ≥0∞}
    (hu_opt : ∀ᵐ p ∂γ, twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k p.1 (u p) p.2 ≤
      twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p + ε₁)
    (hγ_opt : ∫⁻ p, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p ∂γ ≤
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc)
        μ (ρTail (tailLastIdx k.castSucc)) + ε₂) :
    TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
          (liftedPlan u γ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f (fun j q ↦ g j q.1) V k.succ ((liftedPlan u γ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) ≤
      probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail + (ε₁ + ε₂) := by
  have hγ_prob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ_fst, measure_univ]⟩
  let lam := liftedPlan u γ
  have hlam_prob : IsProbabilityMeasure lam := inferInstance
  have hmapLam : AEMeasurable (fun p : X k.castSucc × R (Fin.last N) ↦ (p.1, u p)) γ :=
    measurable_fst.aemeasurable.prodMk hu
  have h1 : TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
      lam (ρTail (tailHead k.castSucc)) = ∫⁻ p, g k (p.1, u p) ∂γ := by
    have hg_ae : AEMeasurable (g k) lam := (hg k).aemeasurable lam
    have hfst_id := @transportCost_fst_eq_lintegral (X k.castSucc × U k)
      (R (tailHead k.castSucc).1) _ _ lam (ρTail (tailHead k.castSucc)) _
      (hρ (tailHead k.castSucc)) (g k) hg_ae
    refine hfst_id.trans ?_
    dsimp only [lam]
    rw [liftedPlan_def]
    exact lintegral_map' (liftedPlan_def u γ ▸ hg_ae) hmapLam
  let stepMap : X k.castSucc × R (Fin.last N) → X k.succ × R (Fin.last N) :=
    fun p ↦ (f k (p.1, u p), p.2)
  have hstepMap : AEMeasurable stepMap γ :=
    ((hf k).aemeasurable.comp_aemeasurable hmapLam).prodMk measurable_snd.aemeasurable
  let σNext := γ.map stepMap
  have hcoup : TauCeti.IsCoupling σNext (lam.map (f k)) (ρTail (tailLastIdx k.castSucc)) :=
    ⟨by dsimp only [σNext, lam]
        rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hstepMap,
          liftedPlan_def, AEMeasurable.map_map_of_aemeasurable (hf k).aemeasurable hmapLam]; rfl,
      by dsimp only [σNext]
         rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hstepMap]
         exact hγ_snd⟩
  have h2 : probCostToGo f (fun j q ↦ g j q.1) V k.succ (lam.map (f k))
        (fun t ↦ ρTail (tailCastSucc t)) ≤
      ∫⁻ p, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.succ (f k (p.1, u p), p.2)
        ∂γ := by
    rw [probCostToGo_eq_twoMarginalTransportCost_tail (hρ := fun t ↦ hρ (tailCastSucc t)) hf hg hV
      k.succ (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))]
    have : IsProbabilityMeasure σNext := hcoup.isProbabilityMeasure
    exact (TauCeti.transportCost_le_lintegral hcoup _).trans_eq
      (lintegral_map' (aemeasurable_twoMarginalGroundCostToGo hf hg hV k.succ σNext) hstepMap)
  have hg_aeγ : AEMeasurable (fun p : X k.castSucc × R (Fin.last N) ↦ g k (p.1, u p)) γ :=
    ((hg k).aemeasurable lam).comp_aemeasurable hmapLam
  have hopt : TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V
        k.castSucc) μ (ρTail (tailLastIdx k.castSucc)) =
      probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail :=
    (probCostToGo_eq_twoMarginalTransportCost_tail hf hg hV k.castSucc μ ρTail).symm
  calc
    TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
          lam (ρTail (tailHead k.castSucc)) +
        probCostToGo f (fun j q ↦ g j q.1) V k.succ (lam.map (f k))
          (fun t ↦ ρTail (tailCastSucc t))
        ≤ ∫⁻ p, twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k p.1 (u p) p.2 ∂γ := by
          rw [h1]
          exact (add_le_add le_rfl h2).trans_eq (lintegral_add_left' hg_aeγ _).symm
    _ ≤ ∫⁻ p, (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p + ε₁) ∂γ :=
        lintegral_mono_ae hu_opt
    _ = (∫⁻ p, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p ∂γ) + ε₁ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail + (ε₁ + ε₂) := by
        rw [hopt] at hγ_opt
        exact (add_le_add hγ_opt le_rfl).trans_eq (by rw [add_assoc, add_comm ε₂ ε₁])

/-- Exact (`ε = 0`) optimality case of
`Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedPlan_le`. -/
theorem probCostToGo_twoMarginalLiftedPlan_eq
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {γ : Measure (X k.castSucc × R (Fin.last N))}
    (hγ_fst : γ.fst = μ) (hγ_snd : γ.snd = ρTail (tailLastIdx k.castSucc))
    {u : X k.castSucc × R (Fin.last N) → U k} (hu : AEMeasurable u γ)
    (hu_opt : ∀ᵐ p ∂γ, twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k p.1 (u p) p.2 ≤
      twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p)
    (hγ_opt : ∫⁻ p, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p ∂γ ≤
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc)
        μ (ρTail (tailLastIdx k.castSucc))) :
    TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
          (liftedPlan u γ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f (fun j q ↦ g j q.1) V k.succ ((liftedPlan u γ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) =
      probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail := by
  have : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ_fst, measure_univ]⟩
  have hle := probCostToGo_twoMarginalLiftedPlan_le hf hg hV hγ_fst hγ_snd hu (ε₁ := 0) (ε₂ := 0)
    (by simpa only [add_zero] using hu_opt) (by simpa only [add_zero] using hγ_opt)
  rw [add_zero, add_zero] at hle
  exact le_antisymm hle (probCostToGo_le f (fun j q ↦ g j q.1) V ((fst_liftedPlan hu).trans hγ_fst))

/-- When the two-marginal optimal transport plan is induced by a transport map
`T : X k.castSucc → R (Fin.last N)`, the lifted control plan simplifies to `liftedMapPlan u T μ`. -/
theorem probCostToGo_twoMarginalLiftedMapPlan_le
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {T : X k.castSucc → R (Fin.last N)} (hT : AEMeasurable T μ)
    (hT_marg : μ.map T = ρTail (tailLastIdx k.castSucc))
    {u : X k.castSucc × R (Fin.last N) → U k} (hu : AEMeasurable u (TauCeti.graphPlan T μ))
    {ε₁ ε₂ : ℝ≥0∞}
    (hu_opt : ∀ᵐ x ∂μ,
      twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k x (u (x, T x)) (T x) ≤
        twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc (x, T x) + ε₁)
    (hT_opt : ∫⁻ x, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc (x, T x) ∂μ ≤
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc)
        μ (ρTail (tailLastIdx k.castSucc)) + ε₂) :
    TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
          (liftedMapPlan u T μ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f (fun j q ↦ g j q.1) V k.succ ((liftedMapPlan u T μ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) ≤
      probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail + (ε₁ + ε₂) := by
  have hγ_fst : (TauCeti.graphPlan T μ).fst = μ := TauCeti.fst_graphPlan hT
  have hγ_snd : (TauCeti.graphPlan T μ).snd = ρTail (tailLastIdx k.castSucc) :=
    (TauCeti.snd_graphPlan hT).trans hT_marg
  have hu_ae : ∀ᵐ p ∂TauCeti.graphPlan T μ,
      twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k p.1 (u p) p.2 ≤
        twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p + ε₁ := by
    have hae := TauCeti.ae_snd_eq_graphPlan hT
    have hpull := (MeasurePreserving.quasiMeasurePreserving ⟨measurable_fst, hγ_fst⟩).ae hu_opt
    filter_upwards [hae, hpull] with p hp hle; rwa [← hp] at hle
  have hT_opt' :
      ∫⁻ p, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc p
          ∂TauCeti.graphPlan T μ ≤
        TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc)
          μ (ρTail (tailLastIdx k.castSucc)) + ε₂ :=
    (TauCeti.lintegral_graphPlan hT
      (aemeasurable_twoMarginalGroundCostToGo hf hg hV k.castSucc
        (TauCeti.graphPlan T μ))).trans_le hT_opt
  rw [← liftedPlan_graphPlan hT hu]
  exact probCostToGo_twoMarginalLiftedPlan_le hf hg hV hγ_fst hγ_snd hu hu_ae hT_opt'

/-- Exact (`ε = 0`) optimality case of
`Papers.arxiv_2302_13550.probCostToGo_twoMarginalLiftedMapPlan_le`. -/
theorem probCostToGo_twoMarginalLiftedMapPlan_eq
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {T : X k.castSucc → R (Fin.last N)} (hT : AEMeasurable T μ)
    (hT_marg : μ.map T = ρTail (tailLastIdx k.castSucc))
    {u : X k.castSucc × R (Fin.last N) → U k} (hu : AEMeasurable u (TauCeti.graphPlan T μ))
    (hu_opt : ∀ᵐ x ∂μ,
      twoMarginalDpaStepCost (R := R (Fin.last N)) f g V k x (u (x, T x)) (T x) ≤
        twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc (x, T x))
    (hT_opt : ∫⁻ x, twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc (x, T x) ∂μ ≤
      TauCeti.transportCost (twoMarginalGroundCostToGo (R := R (Fin.last N)) f g V k.castSucc)
        μ (ρTail (tailLastIdx k.castSucc))) :
    TauCeti.transportCost (fun q : (X k.castSucc × U k) × R k.castSucc ↦ g k q.1)
          (liftedMapPlan u T μ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f (fun j q ↦ g j q.1) V k.succ ((liftedMapPlan u T μ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) =
      probCostToGo f (fun j q ↦ g j q.1) V k.castSucc μ ρTail := by
  have hle := probCostToGo_twoMarginalLiftedMapPlan_le hf hg hV hT hT_marg hu
    (ε₁ := 0) (ε₂ := 0) (by simpa only [add_zero] using hu_opt)
    (by simpa only [add_zero] using hT_opt)
  rw [add_zero, add_zero] at hle
  have huf : AEMeasurable (fun x ↦ u (x, T x)) μ := by
    have hu' := hu; rw [TauCeti.graphPlan_def] at hu'
    exact hu'.comp_aemeasurable (TauCeti.aemeasurable_prodMk_self hT)
  exact le_antisymm hle (probCostToGo_le f (fun j q ↦ g j q.1) V (fst_liftedMapPlan huf))

end CorollaryTwoMarginal

/-! ### Non-vacuity witnesses on ℝ -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: the two-marginal reduction of the 1-step linear integrator from
`δ₀` to `δ₂` equals `2`. -/
theorem probOptimalCost_finOne_real_twoMarginal :
    TauCeti.transportCost
        (twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
          (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2) 0)
        (Measure.dirac 0) (Measure.dirac 2) = 2 := by
  have hcor := probOptimalCost_eq_twoMarginalTransportCost_of_measurable (N := 1)
    (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (f := fun _ p ↦ p.1 + p.2)
    (g := fun _ p ↦ edist p.2 0 ^ 2) (V := fun p ↦ edist p.1 p.2 ^ 2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (by fun_prop)
    (Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac (2 : ℝ))
  exact hcor.symm.trans probOptimalCost_finOne_real_dirac

/-- Non-vacuity witness on `ℝ`: lifting the two-marginal optimal feedback law
`u(x, y) = (y - x) / 2` along `T x := 2` from `δ₀` achieves exact optimal cost `2`. -/
theorem probCostToGo_finOne_real_twoMarginalLiftedMapPlan_eq :
    let X : Fin 2 → Type := fun _ ↦ ℝ
    let f : ∀ k : Fin 1, X k.castSucc × ℝ → X k.succ := fun _ p ↦ p.1 + p.2
    let g : ∀ k : Fin 1, X k.castSucc × ℝ → ℝ≥0∞ := fun _ p ↦ edist p.2 0 ^ 2
    let V : X (Fin.last 1) × ℝ → ℝ≥0∞ := fun p ↦ edist p.1 p.2 ^ 2
    let u : X (0 : Fin 1).castSucc × ℝ → ℝ := fun p ↦ (p.2 - p.1) / 2
    let T : X (0 : Fin 1).castSucc → ℝ := fun _ ↦ 2
    TauCeti.transportCost (fun q : (X (0 : Fin 1).castSucc × ℝ) × ℝ ↦ g 0 q.1)
          (liftedMapPlan u T (Measure.dirac 0)) (Measure.dirac 2) +
        probCostToGo (R := fun _ ↦ ℝ) f (fun j q ↦ g j q.1) V (0 : Fin 1).succ
          ((liftedMapPlan u T (Measure.dirac 0)).map (f 0)) (fun _ ↦ Measure.dirac 2) = 2 := by
  intro X f g V u T
  have hopt :
      TauCeti.transportCost (fun q : (X (0 : Fin 1).castSucc × ℝ) × ℝ ↦ g 0 q.1)
            (liftedMapPlan u T (Measure.dirac 0)) (Measure.dirac 2) +
          probCostToGo (R := fun _ ↦ ℝ) f (fun j q ↦ g j q.1) V (0 : Fin 1).succ
            ((liftedMapPlan u T (Measure.dirac 0)).map (f 0)) (fun _ ↦ Measure.dirac 2) =
        probCostToGo (R := fun _ ↦ ℝ) f (fun j q ↦ g j q.1) V (0 : Fin 1).castSucc
          (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) := by
    refine probCostToGo_twoMarginalLiftedMapPlan_eq (X := X) (R := fun _ ↦ ℝ)
      (U := fun _ ↦ ℝ) (f := f) (g := g) (V := V) (ρTail := fun _ ↦ Measure.dirac (2 : ℝ))
      (fun _ ↦ by dsimp only [X]; fun_prop)
      (fun k ↦ (by dsimp only [X, g]; fun_prop : Measurable (g k)).lowerSemiAnalytic)
      (by dsimp only [X, V]; fun_prop : Measurable V).lowerSemiAnalytic
      (measurable_const : Measurable T).aemeasurable
      ((Measure.map_const (Measure.dirac (0 : ℝ)) (2 : ℝ)).trans (by simp))
      (Measurable.aemeasurable (by fun_prop)) ?_ ?_
    · rw [ae_dirac_eq, Filter.eventually_pure]
      have h0 : twoMarginalDpaStepCost f g V 0 (0 : ℝ) (u ((0 : ℝ), T (0 : ℝ))) (T (0 : ℝ)) =
          2 := by
        have hu0 : u ((0 : ℝ), T (0 : ℝ)) = 1 := by norm_num [u, T]
        rw [twoMarginalDpaStepCost_apply, hu0]
        change g 0 (0, 1) + twoMarginalGroundCostToGo f g V (Fin.last 1) (f 0 (0, 1), 2) = 2
        rw [twoMarginalGroundCostToGo_last]
        dsimp only [f, g, V]
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]; norm_num
      dsimp only [X, f, g, V] at h0 ⊢
      rw [h0, show (0 : Fin 1).castSucc = 0 from rfl, twoMarginalGroundCostToGo_finOne_real]
    · rw [lintegral_dirac (0 : ℝ) (fun x ↦ twoMarginalGroundCostToGo f g V (0 : Fin 1).castSucc
        (x, T x)), show T 0 = 2 from rfl, show (0 : Fin 1).castSucc = 0 from rfl]
      dsimp only [X, f, g, V]
      rw [twoMarginalGroundCostToGo_finOne_real, probOptimalCost_finOne_real_twoMarginal]
  exact hopt.trans probCostToGo_finOne_real_dirac

end Witnesses

end Papers.arxiv_2302_13550
