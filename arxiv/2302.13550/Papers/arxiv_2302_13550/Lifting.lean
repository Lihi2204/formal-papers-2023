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

public import Papers.arxiv_2302_13550.ProbDP

/-!
# Lifting Theorem and Multi-Marginal Separation Principle (Theorem 4.1)

Formalizes Theorem 4.1 of Terpin, Lanzetti, and Dörfler (*Dynamic Programming in Probability
Spaces via Optimal Transport*), together with the Polish Borel Dirac specialization of Example 1.1:

- **Theorem 4.1(i)**: `Papers.arxiv_2302_13550.probCostToGo_eq_multiTransportCost` and
  `Papers.arxiv_2302_13550.probOptimalCost_eq_multiTransportCost` express the probability-space
  cost-to-go and optimal cost on Polish Borel spaces as multi-marginal optimal transport problems
  with transportation cost `Papers.arxiv_2302_13550.groundCostToGo`.
- **Example 1.1 (Dirac specialization)**: `Papers.arxiv_2302_13550.probCostToGo_dirac` and
  `Papers.arxiv_2302_13550.probOptimalCost_dirac` show exact reduction to `groundCostToGo` and
  `groundOptimalCost` on Polish Borel spaces.
- **Theorem 4.1(ii)–(iii)**: `Papers.arxiv_2302_13550.probCostToGo_liftedPlan_le`,
  `Papers.arxiv_2302_13550.probCostToGo_liftedPlan_eq`,
  `Papers.arxiv_2302_13550.probCostToGo_liftedMapPlan_le`, and
  `Papers.arxiv_2302_13550.probCostToGo_liftedMapPlan_eq` construct `(ε₁ + ε₂)`-optimal and
  exact optimal state-input distributions via `Papers.arxiv_2302_13550.liftedPlan` and
  `Papers.arxiv_2302_13550.liftedMapPlan`.

## Main declarations

- `Papers.arxiv_2302_13550.probCostToGo_eq_multiTransportCost`,
  `Papers.arxiv_2302_13550.probCostToGo_eq_multiTransportCost_of_measurable`,
  `Papers.arxiv_2302_13550.probOptimalCost_eq_multiTransportCost`,
  `Papers.arxiv_2302_13550.probOptimalCost_eq_multiTransportCost_of_measurable`:
  Theorem 4.1(i).
- `Papers.arxiv_2302_13550.probCostToGo_dirac`,
  `Papers.arxiv_2302_13550.probCostToGo_dirac_of_measurable`,
  `Papers.arxiv_2302_13550.probOptimalCost_dirac`,
  `Papers.arxiv_2302_13550.probOptimalCost_dirac_of_measurable`: Polish Borel Dirac reduction
  (Example 1.1).
- `Papers.arxiv_2302_13550.dpaStepCost`, `Papers.arxiv_2302_13550.dpaStepCost_def`,
  `Papers.arxiv_2302_13550.dpaStepCost_apply`,
  `Papers.arxiv_2302_13550.groundCostToGo_castSucc_eq_iInf_dpaStepCost`,
  `Papers.arxiv_2302_13550.exists_measurable_dpaStepCost_ae_le`: one-step ground-space Bellman
  objective and Borel measurable `ε`-optimal feedback selection.
- `Papers.arxiv_2302_13550.liftedPlan`, `Papers.arxiv_2302_13550.liftedPlan_def`,
  `Papers.arxiv_2302_13550.fst_liftedPlan`, `Papers.arxiv_2302_13550.liftedMapPlan`,
  `Papers.arxiv_2302_13550.liftedMapPlan_def`, `Papers.arxiv_2302_13550.fst_liftedMapPlan`,
  `Papers.arxiv_2302_13550.liftedPlan_graphPlan`,
  `Papers.arxiv_2302_13550.liftedMapPlan_eq_graphPlan`: lifted state-input plan and
  deterministic transport-map plan API.
- `Papers.arxiv_2302_13550.probCostToGo_liftedPlan_le`,
  `Papers.arxiv_2302_13550.probCostToGo_liftedPlan_eq`,
  `Papers.arxiv_2302_13550.probCostToGo_liftedMapPlan_le`,
  `Papers.arxiv_2302_13550.probCostToGo_liftedMapPlan_eq`: Theorem 4.1(ii)–(iii).
- `Papers.arxiv_2302_13550.probOptimalCost_finOne_real_dirac`,
  `Papers.arxiv_2302_13550.probCostToGo_finOne_real_eq_multiTransportCost`,
  `Papers.arxiv_2302_13550.probCostToGo_finOne_real_liftedMapPlan_eq`: non-vacuity witnesses on
  `ℝ`.

## Source correspondence

- `sections/1_Introduction.tex`: Example 1.1.
- `sections/3B_MainResult.tex`: Theorem 4.1(i)–(iii)
  (`\label{theorem:lifting}`, `\eqref{equation:lifting:optimal-transport}`,
  `\eqref{equation:lifting:optimal-transport:input}`).
- `sections/6_Proof.tex`: proof of Theorem 4.1
  (`\eqref{equation:shorthand:dpa-step}`, `\eqref{equation:auxiliary-plan:definition}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2302_13550

namespace Papers.arxiv_2302_13550

/-! ### Lifting theorem (Theorem 4.1) and Dirac specialization -/

section LiftingTheorem

private lemma polishSpace_ulift (X : Type*) [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (ULift X) :=
  Homeomorph.ulift.isClosedEmbedding.polishSpace

section
universe u v
private lemma map_ulift_down_up {α : Type u} [MeasurableSpace α] (μ : Measure α) :
    (μ.map (ULift.up : α → ULift.{v} α)).map ULift.down = μ := by
  have hd : Measurable (ULift.down : ULift.{v} α → α) := MeasurableEquiv.ulift.measurable
  have hu : Measurable (ULift.up : α → ULift.{v} α) := MeasurableEquiv.ulift.symm.measurable
  rw [Measure.map_map hd hu]
  exact Measure.map_id
end

private lemma transportCost_map_le {A A' B B' : Type*}
    [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B] [MeasurableSpace B']
    {φ : A → A'} (hφ : Measurable φ) {ψ : B → B'} (hψ : Measurable ψ)
    {c' : A' × B' → ℝ≥0∞} {c : A × B → ℝ≥0∞} (hc : ∀ a b, c' (φ a, ψ b) ≤ c (a, b))
    (μ : Measure A) (ν : Measure B) :
    TauCeti.transportCost c' (μ.map φ) (ν.map ψ) ≤ TauCeti.transportCost c μ ν := by
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have hΦ : Measurable (Prod.map φ ψ) := hφ.prodMap hψ
  have hcoup : TauCeti.IsCoupling (π.map (Prod.map φ ψ)) (μ.map φ) (ν.map ψ) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hΦ, ← hπ.fst_eq, Measure.fst,
          Measure.map_map hφ measurable_fst]; rfl,
      by rw [Measure.snd, Measure.map_map measurable_snd hΦ, ← hπ.snd_eq, Measure.snd,
          Measure.map_map hψ measurable_snd]; rfl⟩
  exact (TauCeti.transportCost_le_lintegral hcoup c').trans
    ((lintegral_map_le c' hΦ.aemeasurable).trans (lintegral_mono fun p ↦ hc p.1 p.2))

section MultiPolishBorel

variable {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]

private lemma probCostToGo_le_lintegral_groundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V) :
    ∀ (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
      (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [∀ t, IsProbabilityMeasure (ρTail t)]
      (σ : Measure (X k × (∀ t : TailIdx N k, R t.1))),
      σ.fst = μ → TauCeti.Measure.IsMultiCoupling (σ.map Prod.snd) ρTail →
      probCostToGo f g V k μ ρTail ≤ ∫⁻ p, groundCostToGo f g V k p ∂σ := by
  refine Fin.reverseInduction ?_ ?_
  · intro μ _ ρTail _ σ hfst hsnd
    rw [probCostToGo_last]
    let proj : X (Fin.last N) × (∀ t : TailIdx N (Fin.last N), R t.1) →
        X (Fin.last N) × R (Fin.last N) := fun p ↦ (p.1, p.2 (tailHead (Fin.last N)))
    have hproj : Measurable proj :=
      measurable_fst.prodMk ((measurable_pi_apply (tailHead (Fin.last N))).comp measurable_snd)
    have hcoup : TauCeti.IsCoupling (σ.map proj) μ (ρTail (tailHead (Fin.last N))) :=
      ⟨by rw [Measure.fst, Measure.map_map measurable_fst hproj]; exact hfst,
        by rw [Measure.snd, Measure.map_map measurable_snd hproj]
           exact (Measure.map_map (measurable_pi_apply (tailHead (Fin.last N)))
             measurable_snd).symm.trans (hsnd.marginal_eq (tailHead (Fin.last N)))⟩
    have : IsProbabilityMeasure (σ.map proj) := hcoup.isProbabilityMeasure
    exact (TauCeti.transportCost_le_lintegral hcoup V).trans_eq
      ((lintegral_map' (hV.aemeasurable _) hproj.aemeasurable).trans
        (lintegral_congr fun p ↦ by rw [groundCostToGo_last]))
  · intro k ih μ _ ρTail hρTail σ hfst hsnd
    have hσ_prob : IsProbabilityMeasure σ := ⟨by rw [← Measure.fst_univ, hfst, measure_univ]⟩
    rcases isEmpty_or_nonempty (U k) with hU | hU
    · simp_rw [groundCostToGo_castSucc, iInf_of_empty]; simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let stepObj : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k → ℝ≥0∞ :=
        fun q ↦ g k ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))
      obtain ⟨u, hu_meas, hu_ae⟩ :=
        (lowerSemiAnalytic_stageCost_add_groundCostToGo hf hg hV k).exists_measurable_ae_le_iInf_add
          σ (ENNReal.coe_pos.2 hε).ne'
      let mapLam : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → X k.castSucc × U k :=
        fun p ↦ (p.1, u p)
      have hmapLam : Measurable mapLam := measurable_fst.prodMk hu_meas
      let lam := σ.map mapLam
      have : IsProbabilityMeasure lam := inferInstance
      have hlam_fst : lam.fst = μ := by
        rw [Measure.fst, Measure.map_map measurable_fst hmapLam]; exact hfst
      let mapStage : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) →
          (X k.castSucc × U k) × R k.castSucc := fun p ↦ ((p.1, u p), p.2 (tailHead k.castSucc))
      have hmapStage : Measurable mapStage :=
        hmapLam.prodMk ((measurable_pi_apply (tailHead k.castSucc)).comp measurable_snd)
      have hcoup1 : TauCeti.IsCoupling (σ.map mapStage) lam (ρTail (tailHead k.castSucc)) :=
        ⟨by rw [Measure.fst, Measure.map_map measurable_fst hmapStage]; rfl,
          by rw [Measure.snd, Measure.map_map measurable_snd hmapStage]
             exact (Measure.map_map (measurable_pi_apply (tailHead k.castSucc))
               measurable_snd).symm.trans (hsnd.marginal_eq (tailHead k.castSucc))⟩
      let mapNext : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) →
          X k.succ × (∀ t : TailIdx N k.succ, R t.1) :=
        fun p ↦ (f k (p.1, u p), fun t ↦ p.2 (tailCastSucc t))
      have hmapNext : Measurable mapNext := ((hf k).comp hmapLam).prodMk
        (measurable_pi_iff.2 fun t ↦ (measurable_pi_apply (tailCastSucc t)).comp measurable_snd)
      let σNext := σ.map mapNext
      have hσNext_fst : σNext.fst = lam.map (f k) := by
        rw [Measure.fst, Measure.map_map measurable_fst hmapNext, Measure.map_map (hf k) hmapLam]
        rfl
      let ρNext : ∀ t : TailIdx N k.succ, Measure (R t.1) := fun t ↦ ρTail (tailCastSucc t)
      have : ∀ t, IsProbabilityMeasure (ρNext t) := fun t ↦ hρTail (tailCastSucc t)
      have hσNext_snd : TauCeti.Measure.IsMultiCoupling (σNext.map Prod.snd) ρNext := ⟨fun t ↦ by
        rw [Measure.map_map (measurable_pi_apply t) measurable_snd,
          Measure.map_map ((measurable_pi_apply t).comp measurable_snd) hmapNext]
        exact (Measure.map_map (measurable_pi_apply (tailCastSucc t))
          measurable_snd).symm.trans (hsnd.marginal_eq (tailCastSucc t))⟩
      have h1 : TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) ≤
          ∫⁻ p, g k ((p.1, u p), p.2 (tailHead k.castSucc)) ∂σ := by
        have : IsProbabilityMeasure (σ.map mapStage) := hcoup1.isProbabilityMeasure
        exact (TauCeti.transportCost_le_lintegral hcoup1 (g k)).trans_eq
          (lintegral_map' ((hg k).aemeasurable _) hmapStage.aemeasurable)
      have h2 : probCostToGo f g V k.succ (lam.map (f k)) ρNext ≤
          ∫⁻ p, groundCostToGo f g V k.succ (f k (p.1, u p), fun t ↦ p.2 (tailCastSucc t)) ∂σ :=
        (ih (lam.map (f k)) ρNext σNext hσNext_fst hσNext_snd).trans_eq
          (lintegral_map' (aemeasurable_groundCostToGo hf hg hV k.succ σNext) hmapNext.aemeasurable)
      have hg_ae : AEMeasurable (fun p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) ↦
          g k ((p.1, u p), p.2 (tailHead k.castSucc))) σ :=
        ((hg k).comp_measurable hmapStage).aemeasurable σ
      calc
        probCostToGo f g V k.castSucc μ ρTail
            ≤ TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
                probCostToGo f g V k.succ (lam.map (f k)) ρNext := probCostToGo_le f g V hlam_fst
        _ ≤ ∫⁻ p, stepObj (p, u p) ∂σ :=
            (add_le_add h1 h2).trans_eq (lintegral_add_left' hg_ae _).symm
        _ ≤ ∫⁻ p, ((⨅ v : U k, stepObj (p, v)) + ε) ∂σ := lintegral_mono_ae hu_ae
        _ = (∫⁻ p, groundCostToGo f g V k.castSucc p ∂σ) + ε := by
            simp_rw [show ∀ p, (⨅ v : U k, stepObj (p, v)) = groundCostToGo f g V k.castSucc p
              from fun p ↦ by rw [groundCostToGo_castSucc]]
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end MultiPolishBorel

section SameUnivMultiTransport

universe v

private abbrev OptTailSpace {N : ℕ} (X R : Fin (N + 1) → Type v) (k : Fin (N + 1)) :
    Option (TailIdx N k) → Type v :=
  Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1)

private abbrev OptStepSpace {N : ℕ} (X R : Fin (N + 1) → Type v) (U : Fin N → Type v)
    (k : Fin N) : Option (Option (TailIdx N k.succ)) → Type v :=
  Option.elim' (R k.castSucc) (Option.elim' (X k.castSucc × U k) (fun t : TailIdx N k.succ ↦ R t.1))

private def piOptionEquivProd {A : Type v} {α : Type*} {B : α → Type v}
    [MeasurableSpace A] [∀ a, MeasurableSpace (B a)] :
    (∀ j : Option α, Option.elim' A B j) ≃ᵐ A × (∀ a : α, B a) where
  toFun q := (q none, fun a ↦ q (some a))
  invFun
    | p, none => p.1
    | p, some a => p.2 a
  left_inv _ := funext fun | none => rfl | some _ => rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply none).prodMk
    (measurable_pi_iff.2 fun a ↦ measurable_pi_apply (some a))
  measurable_invFun := measurable_pi_iff.2 fun
    | none => measurable_fst
    | some a => (measurable_pi_apply a).comp measurable_snd

private def tailPiEquiv {N : ℕ} {R : Fin (N + 1) → Type v} [∀ k, MeasurableSpace (R k)]
    (k : Fin N) :
    (∀ t : TailIdx N k.castSucc, R t.1) ≃ᵐ R k.castSucc × (∀ t' : TailIdx N k.succ, R t'.1) :=
  let e1 := MeasurableEquiv.piCongrLeft (fun t : TailIdx N k.castSucc ↦ R t.1)
    (tailEquivOption (N := N) (k := k)).symm
  let e2 : (∀ o : Option (TailIdx N k.succ), R (tailEquivOption.symm o).1) ≃ᵐ
      R k.castSucc × (∀ t' : TailIdx N k.succ, R t'.1) :=
    { toFun := fun f ↦ (f none, fun t' ↦ f (some t'))
      invFun
        | p, none => p.1
        | p, some t' => p.2 t'
      left_inv := fun _ ↦ funext fun | none => rfl | some _ => rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := (measurable_pi_apply none).prodMk
        (measurable_pi_iff.2 fun t' ↦ measurable_pi_apply (some t'))
      measurable_invFun := measurable_pi_iff.2 fun
        | none => measurable_fst
        | some t' => (measurable_pi_apply t').comp measurable_snd }
  e1.symm.trans e2

private lemma tailPiEquiv_symm_eval {N : ℕ} {R : Fin (N + 1) → Type v} [∀ k, MeasurableSpace (R k)]
    (k : Fin N) (a : R k.castSucc) (b : ∀ t' : TailIdx N k.succ, R t'.1) :
    ((tailPiEquiv k).symm (a, b) (tailHead k.castSucc) = a) ∧
      (∀ t' : TailIdx N k.succ, (tailPiEquiv k).symm (a, b) (tailCastSucc t') = b t') :=
  ⟨Equiv.piCongrLeft_apply_apply (fun t : TailIdx N k.castSucc ↦ R t.1)
      (tailEquivOption (N := N) (k := k)).symm _ none,
    fun t' ↦ Equiv.piCongrLeft_apply_apply (fun t : TailIdx N k.castSucc ↦ R t.1)
      (tailEquivOption (N := N) (k := k)).symm _ (some t')⟩

private def tailStepEquiv {N : ℕ} {X R : Fin (N + 1) → Type v} {U : Fin N → Type v}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    (k : Fin N) :
    (∀ j, OptStepSpace X R U k j) ≃ᵐ ((∀ j, OptTailSpace X R k.castSucc j) × U k) :=
  let s1 := piOptionEquivProd.trans ((MeasurableEquiv.refl (R k.castSucc)).prodCongr
    (piOptionEquivProd (A := X k.castSucc × U k) (B := fun t' : TailIdx N k.succ ↦ R t'.1)))
  let s2 : R k.castSucc × ((X k.castSucc × U k) × (∀ t' : TailIdx N k.succ, R t'.1)) ≃ᵐ
      (X k.castSucc × (R k.castSucc × (∀ t' : TailIdx N k.succ, R t'.1))) × U k :=
    { toFun := fun p ↦ ((p.2.1.1, (p.1, p.2.2)), p.2.1.2)
      invFun := fun p ↦ (p.1.2.1, ((p.1.1, p.2), p.1.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
          (measurable_snd.comp (measurable_fst.comp measurable_snd))
      measurable_invFun := (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
          (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))) }
  let s3 := (((MeasurableEquiv.refl _).prodCongr (tailPiEquiv k).symm).trans
    piOptionEquivProd.symm).prodCongr (MeasurableEquiv.refl (U k))
  s1.trans (s2.trans s3)

private lemma tailStepEquiv_eval {N : ℕ} {X R : Fin (N + 1) → Type v} {U : Fin N → Type v}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    (k : Fin N) (q : ∀ j, OptStepSpace X R U k j) :
    ((tailStepEquiv k q).1 none = (q (some none)).1) ∧
      ((tailStepEquiv k q).2 = (q (some none)).2) ∧
      ((tailStepEquiv k q).1 (some (tailHead k.castSucc)) = q none) ∧
      (∀ t : TailIdx N k.succ,
        (tailStepEquiv k q).1 (some (tailCastSucc t)) = q (some (some t))) :=
  ⟨rfl, rfl, (tailPiEquiv_symm_eval k _ _).1, (tailPiEquiv_symm_eval k _ _).2⟩

private lemma iInf_lam_multiTransportCost_eq_freeMarginal {N : ℕ}
    {X R : Fin (N + 1) → Type v} {U : Fin N → Type v}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    (k : Fin N) (μ : Measure (X k.castSucc)) [IsProbabilityMeasure μ]
    (ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1))
    (cStep : (∀ j, OptTailSpace X R k.castSucc j) × U k → ℝ≥0∞) :
    (⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam) (_ : lam.fst = μ),
      multiTransportCost (fun q ↦ cStep (tailStepEquiv k q))
        (Option.rec (motive := fun j ↦ Measure (OptStepSpace X R U k j))
          (ρTail (tailHead k.castSucc))
          (Option.rec (motive := fun j ↦ Measure (Option.elim' (X k.castSucc × U k)
            (fun t : TailIdx N k.succ ↦ R t.1) j))
            lam (fun t ↦ ρTail (tailCastSucc t))))) =
      freeMarginalTransportCost cStep
        (Option.rec (motive := fun j ↦ Measure (OptTailSpace X R k.castSucc j)) μ ρTail) := by
  let E := tailStepEquiv (X := X) (R := R) (U := U) k
  refine le_antisymm (le_freeMarginalTransportCost fun π hπ ↦ ?_)
    (le_iInf₂ fun lam hlam ↦ le_iInf fun hfst ↦ le_multiTransportCost fun σ hσ ↦ ?_)
  · let lam := π.map fun p ↦ (p.1 none, p.2)
    have hmapLam : Measurable (fun p : (∀ j, OptTailSpace X R k.castSucc j) × U k ↦
        (p.1 none, p.2)) :=
      ((measurable_pi_apply none).comp measurable_fst).prodMk measurable_snd
    have : IsProbabilityMeasure π := ⟨by
      rw [← Measure.fst_univ, ← Set.preimage_univ (f := Function.eval none),
        ← Measure.map_apply (measurable_pi_apply none) MeasurableSet.univ, hπ.marginal_eq none]
      exact measure_univ (μ := μ)⟩
    have hlam_prob : IsProbabilityMeasure lam := inferInstance
    have hlam_fst : lam.fst = μ := by
      dsimp only [lam]; rw [Measure.fst, Measure.map_map measurable_fst hmapLam]
      exact (Measure.map_map (measurable_pi_apply none) measurable_fst).symm.trans
        (hπ.marginal_eq none)
    have hσmc : TauCeti.Measure.IsMultiCoupling (π.map E.symm)
        (Option.rec (motive := fun j ↦ Measure (OptStepSpace X R U k j))
          (ρTail (tailHead k.castSucc))
          (Option.rec (motive := fun j ↦ Measure (Option.elim' (X k.castSucc × U k)
            (fun t : TailIdx N k.succ ↦ R t.1) j))
            lam (fun t ↦ ρTail (tailCastSucc t)))) := ⟨fun
      | none => (Measure.map_map (measurable_pi_apply none) E.symm.measurable).trans
          ((Measure.map_map (measurable_pi_apply (some (tailHead k.castSucc)))
            measurable_fst).symm.trans (hπ.marginal_eq (some (tailHead k.castSucc))))
      | some none => (Measure.map_map (measurable_pi_apply (some none)) E.symm.measurable).trans rfl
      | some (some t) => (Measure.map_map (measurable_pi_apply (some (some t)))
          E.symm.measurable).trans ((Measure.map_map (measurable_pi_apply (some (tailCastSucc t)))
            measurable_fst).symm.trans (hπ.marginal_eq (some (tailCastSucc t))))⟩
    exact (iInf₂_le_of_le lam hlam_prob <| iInf_le_of_le hlam_fst <|
      multiTransportCost_le_lintegral hσmc _).trans_eq
      ((lintegral_map_equiv (fun q ↦ cStep (E q)) E.symm).trans
        (lintegral_congr fun p ↦ by simp [E]))
  · have h_subst : ∀ {a b : TailIdx N k.castSucc}, a = b →
        (σ.map E).fst.map (Function.eval (some a)) = ρTail a →
        (σ.map E).fst.map (Function.eval (some b)) = ρTail b := by
      intro a b hab h; subst hab; exact h
    have hπmc : TauCeti.Measure.IsMultiCoupling (σ.map E).fst
        (Option.rec (motive := fun j ↦ Measure (OptTailSpace X R k.castSucc j)) μ ρTail) :=
      ⟨fun j ↦ by
        rcases j with _ | t
        · rw [Measure.fst, Measure.map_map (measurable_pi_apply none) measurable_fst,
            Measure.map_map ((measurable_pi_apply none).comp measurable_fst) E.measurable]
          let πsn : (∀ j, OptStepSpace X R U k j) → X k.castSucc × U k := fun q ↦ q (some none)
          have hπsn : Measurable πsn := measurable_pi_apply (some none)
          have hfst' : σ.map (fun q ↦ (E q).1 none) = (σ.map πsn).fst := by
            rw [Measure.fst, Measure.map_map measurable_fst hπsn]; rfl
          have hm_sn : σ.map πsn = lam := hσ.marginal_eq (some none)
          exact hfst'.trans ((congrArg Measure.fst hm_sn).trans hfst)
        · by_cases h : t.1.1 = k.1
          · refine h_subst (Subtype.ext (Fin.ext h.symm) : tailHead k.castSucc = t) ?_
            have hm : ((σ.map E).fst).map (Function.eval (some (tailHead k.castSucc))) =
                σ.map (Function.eval none) := by
              rw [Measure.fst,
                Measure.map_map (measurable_pi_apply (some (tailHead k.castSucc))) measurable_fst,
                Measure.map_map ((measurable_pi_apply (some (tailHead k.castSucc))).comp
                  measurable_fst) E.measurable]
              exact congrArg (fun fn ↦ σ.map fn)
                (funext fun q ↦ (tailStepEquiv_eval k q).2.2.1)
            exact hm.trans (hσ.marginal_eq none)
          · let t' : TailIdx N k.succ := ⟨t.1, Nat.lt_of_le_of_ne t.2 (Ne.symm h)⟩
            refine h_subst (Subtype.ext rfl : tailCastSucc t' = t) ?_
            have hm : ((σ.map E).fst).map (Function.eval (some (tailCastSucc t'))) =
                σ.map (Function.eval (some (some t'))) := by
              rw [Measure.fst,
                Measure.map_map (measurable_pi_apply (some (tailCastSucc t'))) measurable_fst,
                Measure.map_map ((measurable_pi_apply (some (tailCastSucc t'))).comp
                  measurable_fst) E.measurable]
              exact congrArg (fun fn ↦ σ.map fn)
                (funext fun q ↦ (tailStepEquiv_eval k q).2.2.2 t')
            exact hm.trans (hσ.marginal_eq (some (some t')))⟩
    exact (freeMarginalTransportCost_le_lintegral hπmc cStep).trans_eq (lintegral_map_equiv _ E)

private lemma multiTransportCost_le_probCostToGo_sameUniv {N : ℕ}
    {X R : Fin (N + 1) → Type v} {U : Fin N → Type v}
    [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
    [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
    [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
    [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
    [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V) :
    ∀ (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
      (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [∀ t, IsProbabilityMeasure (ρTail t)],
      multiTransportCost
        (fun q : ∀ j, OptTailSpace X R k j ↦
          groundCostToGo f g V k (q none, fun t ↦ q (some t)))
        (Option.rec (motive := fun j ↦ Measure (OptTailSpace X R k j)) μ ρTail) ≤
        probCostToGo f g V k μ ρTail := by
  refine Fin.reverseInduction ?_ ?_
  · intro μ _ ρTail _
    rw [probCostToGo_last]
    refine TauCeti.le_transportCost fun π hπ ↦ ?_
    let Φ : X (Fin.last N) × R (Fin.last N) → ∀ j, OptTailSpace X R (Fin.last N) j :=
      fun p j ↦ Option.rec (motive := fun j ↦ OptTailSpace X R (Fin.last N) j) p.1
        (fun t ↦ cast (congrArg R (congrArg Subtype.val (tailIdx_last_eq t)).symm) p.2) j
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun
      | none => measurable_fst
      | some t => by
        obtain rfl : t = tailHead (Fin.last N) := tailIdx_last_eq t
        exact measurable_snd
    have hmc : TauCeti.Measure.IsMultiCoupling (π.map Φ)
        (Option.rec (motive := fun j ↦ Measure (OptTailSpace X R (Fin.last N) j)) μ ρTail) :=
      ⟨fun
        | none => (Measure.map_map (measurable_pi_apply none) hΦ).trans hπ.fst_eq
        | some t => by
          obtain rfl : t = tailHead (Fin.last N) := tailIdx_last_eq t
          exact (Measure.map_map (measurable_pi_apply (some (tailHead (Fin.last N)))) hΦ).trans
            hπ.snd_eq⟩
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hV_ae : AEMeasurable (fun q : ∀ j, OptTailSpace X R (Fin.last N) j ↦
        groundCostToGo f g V (Fin.last N) (q none, fun t ↦ q (some t))) (π.map Φ) := by
      have : IsProbabilityMeasure (π.map Φ) := inferInstance
      exact ((lowerSemiAnalytic_groundCostToGo hf hg hV (Fin.last N)).comp_continuous
        (by fun_prop)).aemeasurable _
    exact (multiTransportCost_le_lintegral hmc _).trans_eq
      ((lintegral_map' hV_ae hΦ.aemeasurable).trans
        (lintegral_congr fun p ↦ by
          rw [groundCostToGo_last]
          exact congrArg (fun r ↦ V (p.1, r)) (eq_of_heq (by dsimp only [Φ]; exact cast_heq _ _))))
  · intro k ih μ hμ ρTail hρTail
    rw [probCostToGo_castSucc]
    let ρHead : Measure (R k.castSucc) := ρTail (tailHead k.castSucc)
    have : IsProbabilityMeasure ρHead := hρTail (tailHead k.castSucc)
    let ρNext : ∀ t : TailIdx N k.succ, Measure (R t.1) := fun t ↦ ρTail (tailCastSucc t)
    have : ∀ t, IsProbabilityMeasure (ρNext t) := fun t ↦ hρTail (tailCastSucc t)
    let cStep : (∀ j, OptTailSpace X R k.castSucc j) × U k → ℝ≥0∞ :=
      fun p ↦ g k ((p.1 none, p.2), p.1 (some (tailHead k.castSucc))) +
        groundCostToGo f g V k.succ (f k (p.1 none, p.2), fun t ↦ p.1 (some (tailCastSucc t)))
    have hcStep_eq : cStep =
        (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
          g k ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
            groundCostToGo f g V k.succ (f k (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) ∘
          fun p : (∀ j, OptTailSpace X R k.castSucc j) × U k ↦
            ((p.1 none, fun t ↦ p.1 (some t)), p.2) := rfl
    have hcStep_lsa : LowerSemiAnalytic cStep := by
      have h1 : Continuous (fun q : ∀ j, OptTailSpace X R k.castSucc j ↦ (q none : X k.castSucc)) :=
        continuous_apply none
      have h2 : Continuous (fun q : ∀ j, OptTailSpace X R k.castSucc j ↦
          fun t : TailIdx N k.castSucc ↦ (q (some t) : R t.1)) :=
        continuous_pi fun t ↦ continuous_apply (some t)
      rw [hcStep_eq]
      exact (lowerSemiAnalytic_stageCost_add_groundCostToGo hf hg hV k).comp_continuous
        (((h1.comp continuous_fst).prodMk (h2.comp continuous_fst)).prodMk continuous_snd)
    have hc_eq : ∀ q : ∀ j, OptTailSpace X R k.castSucc j,
        (⨅ u : U k, cStep (q, u)) =
          groundCostToGo f g V k.castSucc (q none, fun t ↦ q (some t)) :=
      fun q ↦ by rw [groundCostToGo_castSucc]
    let μOpt : ∀ j, Measure (OptTailSpace X R k.castSucc j) :=
      Option.rec (motive := fun j ↦ Measure (OptTailSpace X R k.castSucc j)) μ ρTail
    have hμOpt : ∀ j, IsProbabilityMeasure (μOpt j) := fun
      | none => hμ | some t => hρTail t
    calc
      multiTransportCost
          (fun q : ∀ j, OptTailSpace X R k.castSucc j ↦
            groundCostToGo f g V k.castSucc (q none, fun t ↦ q (some t))) μOpt
          = multiTransportCost (fun q ↦ ⨅ u : U k, cStep (q, u)) μOpt := by simp_rw [hc_eq]
      _ = freeMarginalTransportCost cStep μOpt :=
          (@freeMarginalTransportCost_eq_multiTransportCost_iInf _ _ _ _ _ _ _ _ _ _ _ _ _
            μOpt hμOpt cStep hcStep_lsa).symm
      _ = ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam)
            (_ : lam.fst = μ),
            multiTransportCost (fun q ↦ cStep (tailStepEquiv k q))
              (Option.rec (motive := fun j ↦ Measure (OptStepSpace X R U k j)) ρHead
                (Option.rec (motive := fun j ↦ Measure (Option.elim' (X k.castSucc × U k)
                  (fun t : TailIdx N k.succ ↦ R t.1) j)) lam ρNext)) :=
          (iInf_lam_multiTransportCost_eq_freeMarginal k μ ρTail cStep).symm
      _ ≤ ⨅ (lam : Measure (X k.castSucc × U k)) (_ : IsProbabilityMeasure lam)
            (_ : lam.fst = μ),
            TauCeti.transportCost (g k) lam ρHead +
              probCostToGo f g V k.succ (lam.map (f k)) ρNext := by
          refine iInf_mono fun lam ↦ iInf_mono fun hlam ↦ iInf_mono fun _ ↦ ?_
          have : IsProbabilityMeasure lam := hlam
          have : IsProbabilityMeasure (lam.map (f k)) := inferInstance
          let X' := Option.elim' (X k.castSucc × U k) (fun t : TailIdx N k.succ ↦ R t.1)
          let νLam : ∀ j, Measure (X' j) := Option.rec (motive := fun j ↦ Measure (X' j)) lam ρNext
          have hνLam : ∀ j, IsProbabilityMeasure (νLam j) := fun
            | none => hlam | some t => hρTail (tailCastSucc t)
          let l : ∀ j : Option (TailIdx N k.succ), X' j → OptTailSpace X R k.succ j :=
            Option.rec (motive := fun j ↦ X' j → OptTailSpace X R k.succ j) (f k) (fun _ ↦ id)
          have hl : ∀ j, Measurable (l j) := fun | none => hf k | some _ => measurable_id
          let c2 : (∀ j, OptTailSpace X R k.succ j) → ℝ≥0∞ :=
            fun q ↦ groundCostToGo f g V k.succ (q none, fun t ↦ q (some t))
          have hc2_cont : Continuous (fun q : ∀ j, OptTailSpace X R k.succ j ↦
              (q none, fun t ↦ q (some t))) :=
            (continuous_apply none : Continuous (fun q : ∀ j, OptTailSpace X R k.succ j ↦
              (q none : X k.succ))).prodMk
              (continuous_pi fun t ↦ (continuous_apply (some t) :
                Continuous (fun q : ∀ j, OptTailSpace X R k.succ j ↦ (q (some t) : R t.1))))
          have hc2_ae : ∀ π : Measure (∀ j, OptTailSpace X R k.succ j),
              IsProbabilityMeasure π → AEMeasurable c2 π := fun π _ ↦
            ((lowerSemiAnalytic_groundCostToGo hf hg hV k.succ).comp_continuous
              hc2_cont).aemeasurable π
          have hc2_pull_ae : ∀ π : Measure (∀ j, X' j), IsProbabilityMeasure π →
              AEMeasurable (fun q ↦ c2 fun j ↦ l j (q j)) π := fun π _ ↦ by
            have hmap : Measurable (fun (q : ∀ j, X' j) j ↦ l j (q j)) :=
              measurable_pi_iff.2 fun j ↦ (hl j).comp (measurable_pi_apply j)
            exact (((lowerSemiAnalytic_groundCostToGo hf hg hV k.succ).comp_continuous
              hc2_cont).comp_measurable hmap).aemeasurable π
          have hg_ae : ∀ π : Measure (X' none × R k.castSucc),
              IsProbabilityMeasure π → AEMeasurable (g k) π := fun π hπ ↦ by
            let π' : Measure ((X k.castSucc × U k) × R k.castSucc) := π
            have : IsProbabilityMeasure π' := hπ; exact (hg k).aemeasurable π'
          have hadd := @transportCost_add_multiTransportCost (Option (TailIdx N k.succ))
            inferInstance X' (R k.castSucc) inferInstance inferInstance inferInstance
            (none : Option (TailIdx N k.succ)) νLam hνLam ρHead (hρTail (tailHead k.castSucc))
            (g k) (fun q ↦ c2 fun j ↦ l j (q j)) hg_ae hc2_pull_ae
          have hmap := @multiTransportCost_map (Option (TailIdx N k.succ)) inferInstance
            inferInstance X' (OptTailSpace X R k.succ) inferInstance inferInstance inferInstance
            inferInstance νLam hνLam l hl c2 hc2_ae
          have hmap_marg : (fun j ↦ (νLam j).map (l j)) =
              Option.rec (motive := fun j ↦ Measure (OptTailSpace X R k.succ j))
                (lam.map (f k)) ρNext := funext fun | none => rfl | some _ => Measure.map_id
          have hintegrand :
              (fun q : ∀ j, OptStepSpace X R U k j ↦ cStep (tailStepEquiv k q)) =
              (fun q : ∀ j, OptStepSpace X R U k j ↦
                g k (q (some none), q none) + c2 fun j ↦ l j (q (some j))) := by
            funext q
            have hev := tailStepEquiv_eval k q
            dsimp only [cStep, c2, l]
            rw [hev.1, hev.2.1, hev.2.2.1,
              show (fun t ↦ (tailStepEquiv k q).1 (some (tailCastSucc t))) =
                fun t ↦ q (some (some t)) from funext fun t ↦ hev.2.2.2 t]
            rfl
          calc
            multiTransportCost (fun q ↦ cStep (tailStepEquiv k q))
                (Option.rec (motive := fun j ↦ Measure (OptStepSpace X R U k j)) ρHead νLam)
                = multiTransportCost (fun q ↦ g k (q (some none), q none) +
                    c2 fun j ↦ l j (q (some j)))
                    (Option.rec (motive := fun j ↦ Measure (OptStepSpace X R U k j)) ρHead νLam) :=
                  by rw [hintegrand]
            _ = TauCeti.transportCost (g k) lam ρHead +
                  multiTransportCost (fun q ↦ c2 fun j ↦ l j (q j)) νLam := hadd.symm
            _ = TauCeti.transportCost (g k) lam ρHead +
                  multiTransportCost c2 (Option.rec (motive := fun j ↦
                    Measure (OptTailSpace X R k.succ j)) (lam.map (f k)) ρNext) := by
                  rw [hmap, hmap_marg]
            _ ≤ TauCeti.transportCost (g k) lam ρHead +
                  probCostToGo f g V k.succ (lam.map (f k)) ρNext :=
                  add_le_add le_rfl (ih (lam.map (f k)) ρNext)

end SameUnivMultiTransport

section ULiftTransfer

universe u₁ u₂ u₃

private lemma groundCostToGo_ulift {N : ℕ} {X : Fin (N + 1) → Type u₁}
    {R : Fin (N + 1) → Type u₂} {U : Fin N → Type u₃}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ (k : Fin (N + 1)) (x' : ULift.{max u₂ u₃} (X k))
      (rTail' : ∀ t : TailIdx N k, ULift.{max u₁ u₃} (R t.1)),
      groundCostToGo (X := fun k ↦ ULift.{max u₂ u₃} (X k))
        (R := fun k ↦ ULift.{max u₁ u₃} (R k)) (U := fun k ↦ ULift.{max u₁ u₂} (U k))
        (fun k p ↦ ULift.up (f k (p.1.down, p.2.down)))
        (fun k q ↦ g k ((q.1.1.down, q.1.2.down), q.2.down))
        (fun p ↦ V (p.1.down, p.2.down)) k (x', rTail') =
        groundCostToGo f g V k (x'.down, fun t ↦ (rTail' t).down) := by
  refine Fin.reverseInduction (fun _ _ ↦ by rw [groundCostToGo_last, groundCostToGo_last])
    fun k ih x' rTail' ↦ ?_
  rw [groundCostToGo_castSucc, groundCostToGo_castSucc]
  refine Equiv.iInf_congr Equiv.ulift fun u' ↦ ?_
  exact congrArg (g k ((x'.down, u'.down), (rTail' (tailHead k.castSucc)).down) + ·)
    (ih (ULift.up (f k (x'.down, u'.down))) (fun t ↦ rTail' (tailCastSucc t))).symm

private lemma probCostToGo_ulift_le {N : ℕ} {X : Fin (N + 1) → Type u₁}
    {R : Fin (N + 1) → Type u₂} {U : Fin N → Type u₃}
    [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (U k)] [∀ k, MeasurableSpace (R k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ} (hf : ∀ k, Measurable (f k))
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
      (ρTail : ∀ t : TailIdx N k, Measure (R t.1)),
      probCostToGo (X := fun k ↦ ULift.{max u₂ u₃} (X k))
        (R := fun k ↦ ULift.{max u₁ u₃} (R k)) (U := fun k ↦ ULift.{max u₁ u₂} (U k))
        (fun k p ↦ ULift.up (f k (p.1.down, p.2.down)))
        (fun k q ↦ g k ((q.1.1.down, q.1.2.down), q.2.down))
        (fun p ↦ V (p.1.down, p.2.down))
        k (μ.map ULift.up) (fun t ↦ (ρTail t).map ULift.up) ≤
        probCostToGo f g V k μ ρTail := by
  let f' : ∀ k : Fin N,
      ULift.{max u₂ u₃} (X k.castSucc) × ULift.{max u₁ u₂} (U k) → ULift.{max u₂ u₃} (X k.succ) :=
    fun k p ↦ ULift.up (f k (p.1.down, p.2.down))
  let g' : ∀ k : Fin N,
      (ULift.{max u₂ u₃} (X k.castSucc) × ULift.{max u₁ u₂} (U k)) ×
        ULift.{max u₁ u₃} (R k.castSucc) → ℝ≥0∞ :=
    fun k q ↦ g k ((q.1.1.down, q.1.2.down), q.2.down)
  let V' : ULift.{max u₂ u₃} (X (Fin.last N)) × ULift.{max u₁ u₃} (R (Fin.last N)) → ℝ≥0∞ :=
    fun p ↦ V (p.1.down, p.2.down)
  have hf' : ∀ k, Measurable (f' k) := fun k ↦ MeasurableEquiv.ulift.symm.measurable.comp
    ((hf k).comp (MeasurableEquiv.ulift.measurable.prodMap MeasurableEquiv.ulift.measurable))
  refine Fin.reverseInduction ?_ ?_
  · intro μ _ ρTail
    rw [probCostToGo_last, probCostToGo_last]
    exact transportCost_map_le MeasurableEquiv.ulift.symm.measurable
      MeasurableEquiv.ulift.symm.measurable (fun _ _ ↦ le_rfl) μ (ρTail (tailHead (Fin.last N)))
  · intro k ih μ _ ρTail
    rw [probCostToGo_castSucc, probCostToGo_castSucc]
    refine le_iInf₂ fun lam hlam ↦ le_iInf fun hfst ↦ ?_
    have : IsProbabilityMeasure lam := hlam
    let Ψ : X k.castSucc × U k →
        ULift.{max u₂ u₃} (X k.castSucc) × ULift.{max u₁ u₂} (U k) :=
      Prod.map ULift.up ULift.up
    have hΨ : Measurable Ψ :=
      MeasurableEquiv.ulift.symm.measurable.prodMap MeasurableEquiv.ulift.symm.measurable
    let lam' := lam.map Ψ
    have hlam'_prob : IsProbabilityMeasure lam' := inferInstance
    have hlam'_fst : lam'.fst = μ.map ULift.up := by
      dsimp only [lam']
      rw [Measure.fst, Measure.map_map measurable_fst hΨ]
      change lam.map (MeasurableEquiv.ulift.symm ∘ Prod.fst) = μ.map MeasurableEquiv.ulift.symm
      rw [← Measure.map_map MeasurableEquiv.ulift.symm.measurable measurable_fst, ← hfst]; rfl
    have h1 : TauCeti.transportCost (g' k) lam' ((ρTail (tailHead k.castSucc)).map ULift.up) ≤
        TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) :=
      transportCost_map_le hΨ MeasurableEquiv.ulift.symm.measurable (fun _ _ ↦ le_rfl)
        lam (ρTail (tailHead k.castSucc))
    have hf_eq : lam'.map (f' k) = (lam.map (f k)).map ULift.up := by
      dsimp only [lam']
      rw [Measure.map_map (hf' k) hΨ]
      change lam.map (MeasurableEquiv.ulift.symm ∘ f k) =
        (lam.map (f k)).map MeasurableEquiv.ulift.symm
      rw [← Measure.map_map MeasurableEquiv.ulift.symm.measurable (hf k)]
    exact (iInf₂_le_of_le lam' hlam'_prob (iInf_le_of_le hlam'_fst le_rfl)).trans
      (add_le_add h1 (by rw [hf_eq]; exact ih (lam.map (f k)) (fun t ↦ ρTail (tailCastSucc t))))

end ULiftTransfer

section MultiMain

universe u v

variable {N : ℕ} {X R : Fin (N + 1) → Type v} {U : Fin N → Type u}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
  {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
  {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}

/-- On Polish Borel spaces with Borel measurable dynamics and lower semianalytic stage and
terminal costs, `probCostToGo` equals the multi-marginal optimal transport cost with transportation
cost `groundCostToGo`. -/
theorem probCostToGo_eq_multiTransportCost
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [∀ t, IsProbabilityMeasure (ρTail t)] :
    probCostToGo f g V k μ ρTail =
      multiTransportCost
        (fun q : ∀ j : Option (TailIdx N k),
            Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j ↦
          groundCostToGo f g V k (q none, fun t ↦ q (some t)))
        (Option.rec (motive := fun j ↦
          Measure (Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)) μ ρTail) := by
  refine le_antisymm ?_ ?_
  · refine le_multiTransportCost fun π hπ ↦ ?_
    let e : (∀ j : Option (TailIdx N k),
        Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j) → X k × (∀ t : TailIdx N k, R t.1) :=
      fun q ↦ (q none, fun t ↦ q (some t))
    have he : Measurable e :=
      (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun t ↦ measurable_pi_apply (some t))
    let σ := π.map e
    have : IsProbabilityMeasure (Option.rec (motive := fun j ↦
        Measure (Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)) μ ρTail none) :=
      show IsProbabilityMeasure μ from inferInstance
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure none
    have hσ_fst : σ.fst = μ := by
      rw [Measure.fst, Measure.map_map measurable_fst he]; exact hπ.marginal_eq none
    have hσ_snd : TauCeti.Measure.IsMultiCoupling (σ.map Prod.snd) ρTail := ⟨fun t ↦ by
      rw [Measure.map_map (measurable_pi_apply t) measurable_snd,
        Measure.map_map ((measurable_pi_apply t).comp measurable_snd) he]
      exact hπ.marginal_eq (some t)⟩
    exact (probCostToGo_le_lintegral_groundCostToGo hf hg hV k μ ρTail σ hσ_fst
      hσ_snd).trans_eq (lintegral_map' (aemeasurable_groundCostToGo hf hg hV k σ) he.aemeasurable)
  · let X' : Fin (N + 1) → Type (max v u) := fun j ↦ ULift.{max v u} (X j)
    let R' : Fin (N + 1) → Type (max v u) := fun j ↦ ULift.{max v u} (R j)
    let U' : Fin N → Type (max v u) := fun j ↦ ULift.{v} (U j)
    let _ (j : Fin (N + 1)) : PolishSpace (X' j) := polishSpace_ulift (X j)
    let _ (j : Fin (N + 1)) : PolishSpace (R' j) := polishSpace_ulift (R j)
    let _ (j : Fin N) : PolishSpace (U' j) := polishSpace_ulift (U j)
    let f' : ∀ j : Fin N, X' j.castSucc × U' j → X' j.succ :=
      fun j p ↦ ULift.up (f j (p.1.down, p.2.down))
    let g' : ∀ j : Fin N, (X' j.castSucc × U' j) × R' j.castSucc → ℝ≥0∞ :=
      fun j q ↦ g j ((q.1.1.down, q.1.2.down), q.2.down)
    let V' : X' (Fin.last N) × R' (Fin.last N) → ℝ≥0∞ := fun p ↦ V (p.1.down, p.2.down)
    have hf' : ∀ j, Measurable (f' j) := fun j ↦ MeasurableEquiv.ulift.symm.measurable.comp
      ((hf j).comp (MeasurableEquiv.ulift.measurable.prodMap MeasurableEquiv.ulift.measurable))
    have hg' : ∀ j, LowerSemiAnalytic (g' j) := fun j ↦ (hg j).comp_continuous
      (((Homeomorph.ulift.continuous.comp continuous_fst.fst).prodMk
        (Homeomorph.ulift.continuous.comp continuous_fst.snd)).prodMk
          (Homeomorph.ulift.continuous.comp continuous_snd))
    have hV' : LowerSemiAnalytic V' :=
      hV.comp_continuous ((Homeomorph.ulift.continuous.comp continuous_fst).prodMk
        (Homeomorph.ulift.continuous.comp continuous_snd))
    have h1 : multiTransportCost
          (fun q : ∀ j : Option (TailIdx N k),
              Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j ↦
            groundCostToGo f g V k (q none, fun t ↦ q (some t)))
          (Option.rec (motive := fun j ↦
            Measure (Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)) μ ρTail) ≤
        multiTransportCost
          (fun q : ∀ j : Option (TailIdx N k),
              Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j ↦
            groundCostToGo f' g' V' k (q none, fun t ↦ q (some t)))
          (Option.rec (motive := fun j ↦
              Measure (Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j))
            (μ.map ULift.up) (fun t ↦ (ρTail t).map ULift.up)) := by
      refine le_multiTransportCost fun σ' hσ' ↦ ?_
      let downMap : (∀ j : Option (TailIdx N k),
            Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j) →
          (∀ j : Option (TailIdx N k), Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j) :=
        fun q j ↦ Option.rec (motive := fun j ↦
          Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)
          (q none).down (fun t ↦ (q (some t)).down) j
      have hdown : Measurable downMap := measurable_pi_iff.2 fun
        | none => MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply none)
        | some t => MeasurableEquiv.ulift.measurable.comp (measurable_pi_apply (some t))
      let π0 : (∀ j : Option (TailIdx N k),
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j) → X' k := Function.eval none
      let πt (t : TailIdx N k) : (∀ j : Option (TailIdx N k),
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j) → R' t.1 :=
        Function.eval (some t)
      have hmc : TauCeti.Measure.IsMultiCoupling (σ'.map downMap)
          (Option.rec (motive := fun j ↦
            Measure (Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)) μ ρTail) := ⟨fun
        | none => (Measure.map_map (measurable_pi_apply none) hdown).trans (by
            change σ'.map (MeasurableEquiv.ulift ∘ π0) = μ
            rw [← Measure.map_map MeasurableEquiv.ulift.measurable (measurable_pi_apply none)]
            have hm0 : σ'.map π0 = μ.map ULift.up := hσ'.marginal_eq none
            rw [hm0]; exact map_ulift_down_up μ)
        | some t => (Measure.map_map (measurable_pi_apply (some t)) hdown).trans (by
            change σ'.map (MeasurableEquiv.ulift ∘ πt t) = ρTail t
            rw [← Measure.map_map MeasurableEquiv.ulift.measurable (measurable_pi_apply (some t))]
            have hmt : σ'.map (πt t) = (ρTail t).map ULift.up := hσ'.marginal_eq (some t)
            rw [hmt]; exact map_ulift_down_up (ρTail t))⟩
      refine (multiTransportCost_le_lintegral hmc _).trans ((lintegral_map_le _
        hdown.aemeasurable).trans_eq (lintegral_congr fun q ↦ ?_))
      exact (groundCostToGo_ulift f g V k (q none) (fun t ↦ q (some t))).symm
    have : IsProbabilityMeasure (μ.map ULift.up) := inferInstance
    have : ∀ t, IsProbabilityMeasure ((ρTail t).map ULift.up) := fun _ ↦ inferInstance
    refine h1.trans ((multiTransportCost_le_probCostToGo_sameUniv hf' hg' hV' k
      (μ.map ULift.up) (fun t ↦ (ρTail t).map ULift.up)).trans ?_)
    dsimp only [f', g', V']
    exact probCostToGo_ulift_le hf g V k μ ρTail

/-- Borel measurable specialization of
`Papers.arxiv_2302_13550.probCostToGo_eq_multiTransportCost`. -/
theorem probCostToGo_eq_multiTransportCost_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (k : Fin (N + 1)) (μ : Measure (X k)) [IsProbabilityMeasure μ]
    (ρTail : ∀ t : TailIdx N k, Measure (R t.1)) [∀ t, IsProbabilityMeasure (ρTail t)] :
    probCostToGo f g V k μ ρTail =
      multiTransportCost
        (fun q : ∀ j : Option (TailIdx N k),
            Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j ↦
          groundCostToGo f g V k (q none, fun t ↦ q (some t)))
        (Option.rec (motive := fun j ↦
          Measure (Option.elim' (X k) (fun t : TailIdx N k ↦ R t.1) j)) μ ρTail) :=
  probCostToGo_eq_multiTransportCost hf (fun j ↦ (hg j).lowerSemiAnalytic) hV.lowerSemiAnalytic
    k μ ρTail

/-- On Polish Borel spaces, `probOptimalCost` equals the multi-marginal optimal transport problem
between `μ₀` and `(ρ 0, ..., ρ N)` with cost `groundCostToGo f g V 0`. -/
theorem probOptimalCost_eq_multiTransportCost
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [∀ k, IsProbabilityMeasure (ρ k)] :
    probOptimalCost f g V μ₀ ρ =
      multiTransportCost
        (fun q : ∀ j : Option (Fin (N + 1)), Option.elim' (X 0) R j ↦
          groundCostToGo f g V 0 (q none, fun t ↦ q (some t.1)))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' (X 0) R j)) μ₀ ρ) := by
  rw [probOptimalCost_eq_probCostToGo_zero, probCostToGo_eq_multiTransportCost hf hg hV 0 μ₀]
  let E : (∀ j : Option (Fin (N + 1)), Option.elim' (X 0) R j) ≃ᵐ
      (∀ j : Option (TailIdx N 0), Option.elim' (X 0) (fun t : TailIdx N 0 ↦ R t.1) j) :=
    { toFun := fun q j ↦ Option.rec (motive := fun j ↦
          Option.elim' (X 0) (fun t : TailIdx N 0 ↦ R t.1) j) (q none) (fun t ↦ q (some t.1)) j
      invFun := fun q j ↦ Option.rec (motive := fun j ↦ Option.elim' (X 0) R j)
        (q none) (fun i ↦ q (some ((tailZeroEquiv N).symm i))) j
      left_inv := fun q ↦ funext fun | none => rfl | some _ => rfl
      right_inv := fun q ↦ funext fun | none => rfl | some _ => rfl
      measurable_toFun := measurable_pi_iff.2 fun
        | none => measurable_pi_apply none | some t => measurable_pi_apply (some t.1)
      measurable_invFun := measurable_pi_iff.2 fun
        | none => measurable_pi_apply none
        | some i => measurable_pi_apply (some ((tailZeroEquiv N).symm i)) }
  refine le_antisymm (le_multiTransportCost fun σ hσ ↦ ?_) (le_multiTransportCost fun π hπ ↦ ?_)
  · have hmc : TauCeti.Measure.IsMultiCoupling (σ.map E)
        (Option.rec (motive := fun j ↦
          Measure (Option.elim' (X 0) (fun t : TailIdx N 0 ↦ R t.1) j)) μ₀ (fun t ↦ ρ t.1)) :=
      ⟨fun
        | none => (Measure.map_map (measurable_pi_apply none) E.measurable).trans
            (hσ.marginal_eq none)
        | some t => (Measure.map_map (measurable_pi_apply (some t)) E.measurable).trans
            (hσ.marginal_eq (some t.1))⟩
    exact (multiTransportCost_le_lintegral hmc _).trans_eq (lintegral_map_equiv _ E)
  · have hmc : TauCeti.Measure.IsMultiCoupling (π.map E.symm)
        (Option.rec (motive := fun j ↦ Measure (Option.elim' (X 0) R j)) μ₀ ρ) := ⟨fun
      | none => (Measure.map_map (measurable_pi_apply none) E.symm.measurable).trans
          (hπ.marginal_eq none)
      | some i => (Measure.map_map (measurable_pi_apply (some i)) E.symm.measurable).trans
          (hπ.marginal_eq (some ((tailZeroEquiv N).symm i)))⟩
    exact (multiTransportCost_le_lintegral hmc _).trans_eq (lintegral_map_equiv _ E.symm)

/-- Borel measurable specialization of
`Papers.arxiv_2302_13550.probOptimalCost_eq_multiTransportCost`. -/
theorem probOptimalCost_eq_multiTransportCost_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (ρ : ∀ k : Fin (N + 1), Measure (R k)) [∀ k, IsProbabilityMeasure (ρ k)] :
    probOptimalCost f g V μ₀ ρ =
      multiTransportCost
        (fun q : ∀ j : Option (Fin (N + 1)), Option.elim' (X 0) R j ↦
          groundCostToGo f g V 0 (q none, fun t ↦ q (some t.1)))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' (X 0) R j)) μ₀ ρ) :=
  probOptimalCost_eq_multiTransportCost hf (fun j ↦ (hg j).lowerSemiAnalytic) hV.lowerSemiAnalytic
    μ₀ ρ

end MultiMain

/-! #### Dirac specialization on Polish Borel spaces (Example 1.1) -/

section DiracSpecialization

universe u₁ u₂ u₃

variable {N : ℕ} {X : Fin (N + 1) → Type u₁} {R : Fin (N + 1) → Type u₂} {U : Fin N → Type u₃}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
  {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
  {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}

/-- On Polish Borel spaces, `probCostToGo` at Dirac marginals reduces exactly to
`groundCostToGo`. -/
theorem probCostToGo_dirac
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (k : Fin (N + 1)) (x : X k) (rTail : ∀ t : TailIdx N k, R t.1) :
    probCostToGo f g V k (Measure.dirac x) (fun t ↦ Measure.dirac (rTail t)) =
      groundCostToGo f g V k (x, rTail) := by
  refine le_antisymm ?_ ?_
  · let σ : Measure (X k × (∀ t : TailIdx N k, R t.1)) := Measure.dirac (x, rTail)
    have hfst : σ.fst = Measure.dirac x := by rw [Measure.fst, Measure.map_dirac' measurable_fst]
    have hsnd : TauCeti.Measure.IsMultiCoupling (σ.map Prod.snd)
        (fun t ↦ Measure.dirac (rTail t)) := ⟨fun t ↦ by
      rw [Measure.map_map (measurable_pi_apply t) measurable_snd,
        Measure.map_dirac' ((measurable_pi_apply t).comp measurable_snd)]; rfl⟩
    exact (probCostToGo_le_lintegral_groundCostToGo hf hg hV k (Measure.dirac x)
      (fun t ↦ Measure.dirac (rTail t)) σ hfst hsnd).trans_eq (lintegral_dirac _ _)
  · let X' : Fin (N + 1) → Type (max u₁ u₂ u₃) := fun j ↦ ULift.{max u₂ u₃} (X j)
    let R' : Fin (N + 1) → Type (max u₁ u₂ u₃) := fun j ↦ ULift.{max u₁ u₃} (R j)
    let U' : Fin N → Type (max u₁ u₂ u₃) := fun j ↦ ULift.{max u₁ u₂} (U j)
    let _ (j : Fin (N + 1)) : PolishSpace (X' j) := polishSpace_ulift (X j)
    let _ (j : Fin (N + 1)) : PolishSpace (R' j) := polishSpace_ulift (R j)
    let _ (j : Fin N) : PolishSpace (U' j) := polishSpace_ulift (U j)
    let f' : ∀ j : Fin N, X' j.castSucc × U' j → X' j.succ :=
      fun j p ↦ ULift.up (f j (p.1.down, p.2.down))
    let g' : ∀ j : Fin N, (X' j.castSucc × U' j) × R' j.castSucc → ℝ≥0∞ :=
      fun j q ↦ g j ((q.1.1.down, q.1.2.down), q.2.down)
    let V' : X' (Fin.last N) × R' (Fin.last N) → ℝ≥0∞ := fun p ↦ V (p.1.down, p.2.down)
    have hf' : ∀ j, Measurable (f' j) := fun j ↦ MeasurableEquiv.ulift.symm.measurable.comp
      ((hf j).comp (MeasurableEquiv.ulift.measurable.prodMap MeasurableEquiv.ulift.measurable))
    have hg' : ∀ j, LowerSemiAnalytic (g' j) := fun j ↦ (hg j).comp_continuous
      (((Homeomorph.ulift.continuous.comp continuous_fst.fst).prodMk
        (Homeomorph.ulift.continuous.comp continuous_fst.snd)).prodMk
          (Homeomorph.ulift.continuous.comp continuous_snd))
    have hV' : LowerSemiAnalytic V' :=
      hV.comp_continuous ((Homeomorph.ulift.continuous.comp continuous_fst).prodMk
        (Homeomorph.ulift.continuous.comp continuous_snd))
    let x' : X' k := ULift.up x
    let rTail' : ∀ t : TailIdx N k, R' t.1 := fun t ↦ ULift.up (rTail t)
    have hmarg :
        Option.rec (motive := fun j ↦
            Measure (Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j))
          (Measure.dirac x') (fun t ↦ Measure.dirac (rTail' t)) =
        fun j ↦ Measure.dirac (Option.rec (motive := fun j ↦
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j) x' rTail' j) := by
      funext j; rcases j with _ | t <;> rfl
    have hmt : multiTransportCost
        (fun q : ∀ j : Option (TailIdx N k),
            Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j ↦
          groundCostToGo f' g' V' k (q none, fun t ↦ q (some t)))
        (fun j ↦ Measure.dirac (Option.rec (motive := fun j ↦
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j) x' rTail' j)) =
        groundCostToGo f' g' V' k (x', rTail') := by
      rw [multiTransportCost_dirac]
    have hulift_prob :
        probCostToGo f' g' V' k (Measure.dirac x') (fun t ↦ Measure.dirac (rTail' t)) ≤
          probCostToGo f g V k (Measure.dirac x) (fun t ↦ Measure.dirac (rTail t)) := by
      have hdirac_x : (Measure.dirac x).map ULift.up = Measure.dirac x' :=
        Measure.map_dirac' MeasurableEquiv.ulift.symm.measurable x
      have hdirac_r : (fun t : TailIdx N k ↦ (Measure.dirac (rTail t)).map ULift.up) =
          fun t ↦ Measure.dirac (rTail' t) := funext fun t ↦
        Measure.map_dirac' MeasurableEquiv.ulift.symm.measurable (rTail t)
      rw [← hdirac_x, ← hdirac_r]
      exact probCostToGo_ulift_le hf g V k (Measure.dirac x) (fun t ↦ Measure.dirac (rTail t))
    rw [← groundCostToGo_ulift f g V k x' rTail', ← hmt]
    refine le_trans (le_of_eq (congrArg (multiTransportCost
      (fun q : ∀ j : Option (TailIdx N k),
          Option.elim' (X' k) (fun t : TailIdx N k ↦ R' t.1) j ↦
        groundCostToGo f' g' V' k (q none, fun t ↦ q (some t)))) hmarg.symm)) ?_
    exact (multiTransportCost_le_probCostToGo_sameUniv hf' hg' hV' k (Measure.dirac x')
      (fun t ↦ Measure.dirac (rTail' t))).trans hulift_prob

/-- Borel measurable version of `Papers.arxiv_2302_13550.probCostToGo_dirac`. -/
theorem probCostToGo_dirac_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (k : Fin (N + 1)) (x : X k) (rTail : ∀ t : TailIdx N k, R t.1) :
    probCostToGo f g V k (Measure.dirac x) (fun t ↦ Measure.dirac (rTail t)) =
      groundCostToGo f g V k (x, rTail) :=
  probCostToGo_dirac hf (fun j ↦ (hg j).lowerSemiAnalytic) hV.lowerSemiAnalytic k x rTail

/-- On Polish Borel spaces, `probOptimalCost` at Dirac marginals reduces exactly to
`groundOptimalCost`. -/
theorem probOptimalCost_dirac
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    probOptimalCost f g V (Measure.dirac x₀) (fun k ↦ Measure.dirac (r k)) =
      groundOptimalCost f g V x₀ r := by
  rw [probOptimalCost_eq_probCostToGo_zero, probCostToGo_dirac hf hg hV,
    groundOptimalCost_eq_groundCostToGo_zero]

/-- Borel measurable version of `Papers.arxiv_2302_13550.probOptimalCost_dirac`. -/
theorem probOptimalCost_dirac_of_measurable
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    probOptimalCost f g V (Measure.dirac x₀) (fun k ↦ Measure.dirac (r k)) =
      groundOptimalCost f g V x₀ r :=
  probOptimalCost_dirac hf (fun j ↦ (hg j).lowerSemiAnalytic) hV.lowerSemiAnalytic x₀ r

end DiracSpecialization

/-! #### Optimal state-input plan and transport-map construction (Theorem 4.1(ii)–(iii)) -/

/-- One-step ground-space Bellman objective
`c_k(x_k, u_k, y) = g_k((x_k, u_k), y_k) + j_{k+1}(f_k(x_k, u_k), y_{k+1..N})`. -/
def dpaStepCost {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) (k : Fin N) (x : X k.castSucc) (u : U k)
    (rTail : ∀ t : TailIdx N k.castSucc, R t.1) : ℝ≥0∞ :=
  g k ((x, u), rTail (tailHead k.castSucc)) +
    groundCostToGo f g V k.succ (f k (x, u), fun t ↦ rTail (tailCastSucc t))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.dpaStepCost`. -/
theorem dpaStepCost_def {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) (k : Fin N) (x : X k.castSucc) (u : U k)
    (rTail : ∀ t : TailIdx N k.castSucc, R t.1) :
    dpaStepCost f g V k x u rTail =
      g k ((x, u), rTail (tailHead k.castSucc)) +
        groundCostToGo f g V k.succ (f k (x, u), fun t ↦ rTail (tailCastSucc t)) := rfl

@[simp, grind =] theorem dpaStepCost_apply {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) (k : Fin N) (x : X k.castSucc) (u : U k)
    (rTail : ∀ t : TailIdx N k.castSucc, R t.1) :
    dpaStepCost f g V k x u rTail =
      g k ((x, u), rTail (tailHead k.castSucc)) +
        groundCostToGo f g V k.succ (f k (x, u), fun t ↦ rTail (tailCastSucc t)) := rfl

/-- `groundCostToGo` at `k.castSucc` is the pointwise infimum of `dpaStepCost` over `u : U k`. -/
theorem groundCostToGo_castSucc_eq_iInf_dpaStepCost {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) (k : Fin N)
    (p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) :
    groundCostToGo f g V k.castSucc p = ⨅ u : U k, dpaStepCost f g V k p.1 u p.2 := by
  rw [groundCostToGo_castSucc]; rfl

section LiftedPlans

variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- State-input distribution `λ_k = (π_X, u)_# γ` lifted from a ground-space feedback policy `u`
and a coupling `γ` between state and reference. -/
def liftedPlan [MeasurableSpace Y] (u : X × Y → U) (γ : Measure (X × Y)) : Measure (X × U) :=
  γ.map fun p ↦ (p.1, u p)

/-- Definitional unfolding of `Papers.arxiv_2302_13550.liftedPlan`. -/
theorem liftedPlan_def [MeasurableSpace Y] (u : X × Y → U) (γ : Measure (X × Y)) :
    liftedPlan u γ = γ.map fun p ↦ (p.1, u p) := rfl

/-- `liftedPlan u γ` is a probability measure whenever `γ` is a probability measure. -/
scoped instance instIsProbabilityMeasureLiftedPlan [MeasurableSpace Y] (u : X × Y → U)
    (γ : Measure (X × Y)) [IsProbabilityMeasure γ] : IsProbabilityMeasure (liftedPlan u γ) := by
  rw [liftedPlan_def]; infer_instance

@[simp, grind =] theorem fst_liftedPlan [MeasurableSpace Y] {u : X × Y → U}
    {γ : Measure (X × Y)} (hu : AEMeasurable u γ) : (liftedPlan u γ).fst = γ.fst := by
  rw [liftedPlan_def]; exact Measure.fst_map_prodMk₀ measurable_fst.aemeasurable hu

/-- Deterministic state-input distribution `(id, u(·, T(·)))_# μ` induced by a transport map `T`
and a ground-space feedback policy `u`. -/
def liftedMapPlan (u : X × Y → U) (T : X → Y) (μ : Measure X) : Measure (X × U) :=
  μ.map fun x ↦ (x, u (x, T x))

/-- Definitional unfolding of `Papers.arxiv_2302_13550.liftedMapPlan`. -/
theorem liftedMapPlan_def (u : X × Y → U) (T : X → Y) (μ : Measure X) :
    liftedMapPlan u T μ = μ.map fun x ↦ (x, u (x, T x)) := rfl

/-- `liftedMapPlan u T μ` is a probability measure whenever `μ` is a probability measure. -/
scoped instance instIsProbabilityMeasureLiftedMapPlan (u : X × Y → U) (T : X → Y) (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (liftedMapPlan u T μ) := by
  rw [liftedMapPlan_def]; infer_instance

@[simp, grind =] theorem fst_liftedMapPlan {u : X × Y → U} {T : X → Y} {μ : Measure X}
    (hu : AEMeasurable (fun x ↦ u (x, T x)) μ) :
    (liftedMapPlan u T μ).fst = μ := by
  rw [liftedMapPlan_def]; exact (Measure.fst_map_prodMk₀ aemeasurable_id hu).trans Measure.map_id

/-- Lifting a graph plan recovers `liftedMapPlan`. -/
@[simp, grind =] theorem liftedPlan_graphPlan [MeasurableSpace Y] {u : X × Y → U} {T : X → Y}
    {μ : Measure X} (hT : AEMeasurable T μ) (hu : AEMeasurable u (TauCeti.graphPlan T μ)) :
    liftedPlan u (TauCeti.graphPlan T μ) = liftedMapPlan u T μ := by
  rw [liftedPlan_def, TauCeti.map_graphPlan hT (measurable_fst.aemeasurable.prodMk hu),
    liftedMapPlan_def]

/-- `liftedMapPlan u T μ` equals the graph plan of `x ↦ u (x, T x)`. -/
theorem liftedMapPlan_eq_graphPlan (u : X × Y → U) (T : X → Y) (μ : Measure X) :
    liftedMapPlan u T μ = TauCeti.graphPlan (fun x ↦ u (x, T x)) μ := by
  rw [liftedMapPlan_def, TauCeti.graphPlan_def]

end LiftedPlans

section MultiLiftedTheorems

variable {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
  {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
  {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}

/-- Combining an `ε₁`-optimal ground selector `u` with an `ε₂`-optimal multi-marginal coupling `γ`
produces an `(ε₁ + ε₂)`-optimal state-input plan `liftedPlan u γ`. -/
theorem probCostToGo_liftedPlan_le
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [hρ : ∀ t, IsProbabilityMeasure (ρTail t)]
    {γ : Measure (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1))}
    (hγ_fst : γ.fst = μ) (hγ_snd : TauCeti.Measure.IsMultiCoupling (γ.map Prod.snd) ρTail)
    {u : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → U k} (hu : AEMeasurable u γ)
    {ε₁ ε₂ : ℝ≥0∞}
    (hu_opt : ∀ᵐ p ∂γ, dpaStepCost f g V k p.1 (u p) p.2 ≤ groundCostToGo f g V k.castSucc p + ε₁)
    (hγ_opt : ∫⁻ p, groundCostToGo f g V k.castSucc p ∂γ ≤
      probCostToGo f g V k.castSucc μ ρTail + ε₂) :
    TauCeti.transportCost (g k) (liftedPlan u γ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ ((liftedPlan u γ).map (f k)) (fun t ↦ ρTail (tailCastSucc t)) ≤
      probCostToGo f g V k.castSucc μ ρTail + (ε₁ + ε₂) := by
  have : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ_fst, measure_univ]⟩
  let lam := liftedPlan u γ
  have hmapLam : AEMeasurable (fun p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) ↦
      (p.1, u p)) γ := measurable_fst.aemeasurable.prodMk hu
  let mapStage : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) →
      (X k.castSucc × U k) × R k.castSucc := fun p ↦ ((p.1, u p), p.2 (tailHead k.castSucc))
  have hmapStage : AEMeasurable mapStage γ :=
    hmapLam.prodMk ((measurable_pi_apply (tailHead k.castSucc)).comp measurable_snd).aemeasurable
  have hcoup1 : TauCeti.IsCoupling (γ.map mapStage) lam (ρTail (tailHead k.castSucc)) :=
    ⟨by rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        hmapStage]; rfl,
      by rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          hmapStage]
         exact (Measure.map_map (measurable_pi_apply (tailHead k.castSucc))
           measurable_snd).symm.trans (hγ_snd.marginal_eq (tailHead k.castSucc))⟩
  let mapNext : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) →
      X k.succ × (∀ t : TailIdx N k.succ, R t.1) :=
    fun p ↦ (f k (p.1, u p), fun t ↦ p.2 (tailCastSucc t))
  have hmapNext : AEMeasurable mapNext γ := ((hf k).aemeasurable.comp_aemeasurable hmapLam).prodMk
    (measurable_pi_iff.2 fun t ↦
      (measurable_pi_apply (tailCastSucc t)).comp measurable_snd).aemeasurable
  let σNext := γ.map mapNext
  have hσNext_fst : σNext.fst = lam.map (f k) := by
    dsimp only [σNext, lam]
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmapNext,
      liftedPlan_def, AEMeasurable.map_map_of_aemeasurable (hf k).aemeasurable hmapLam]; rfl
  let ρNext : ∀ t : TailIdx N k.succ, Measure (R t.1) := fun t ↦ ρTail (tailCastSucc t)
  have : ∀ t, IsProbabilityMeasure (ρNext t) := fun t ↦ hρ (tailCastSucc t)
  have hσNext_snd : TauCeti.Measure.IsMultiCoupling (σNext.map Prod.snd) ρNext := ⟨fun t ↦ by
    rw [Measure.map_map (measurable_pi_apply t) measurable_snd, AEMeasurable.map_map_of_aemeasurable
      ((measurable_pi_apply t).comp measurable_snd).aemeasurable hmapNext]
    exact (Measure.map_map (measurable_pi_apply (tailCastSucc t))
      measurable_snd).symm.trans (hγ_snd.marginal_eq (tailCastSucc t))⟩
  have h1 : TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) ≤
      ∫⁻ p, g k ((p.1, u p), p.2 (tailHead k.castSucc)) ∂γ := by
    have : IsProbabilityMeasure (γ.map mapStage) := hcoup1.isProbabilityMeasure
    exact (TauCeti.transportCost_le_lintegral hcoup1 (g k)).trans_eq
      (lintegral_map' ((hg k).aemeasurable _) hmapStage)
  have h2 : probCostToGo f g V k.succ (lam.map (f k)) ρNext ≤
      ∫⁻ p, groundCostToGo f g V k.succ (f k (p.1, u p), fun t ↦ p.2 (tailCastSucc t)) ∂γ :=
    (probCostToGo_le_lintegral_groundCostToGo hf hg hV k.succ (lam.map (f k))
      ρNext σNext hσNext_fst hσNext_snd).trans_eq
      (have : IsProbabilityMeasure σNext := inferInstance
      lintegral_map' (aemeasurable_groundCostToGo hf hg hV k.succ σNext) hmapNext)
  have hg_ae : AEMeasurable (fun p : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) ↦
      g k ((p.1, u p), p.2 (tailHead k.castSucc))) γ :=
    ((hg k).aemeasurable (γ.map mapStage)).comp_aemeasurable hmapStage
  calc
    TauCeti.transportCost (g k) lam (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ (lam.map (f k)) ρNext
        ≤ ∫⁻ p, dpaStepCost f g V k p.1 (u p) p.2 ∂γ :=
          (add_le_add h1 h2).trans_eq (lintegral_add_left' hg_ae _).symm
    _ ≤ ∫⁻ p, (groundCostToGo f g V k.castSucc p + ε₁) ∂γ := lintegral_mono_ae hu_opt
    _ = (∫⁻ p, groundCostToGo f g V k.castSucc p ∂γ) + ε₁ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ probCostToGo f g V k.castSucc μ ρTail + (ε₁ + ε₂) :=
        (add_le_add hγ_opt le_rfl).trans_eq (by rw [add_assoc, add_comm ε₂ ε₁])

/-- Exact (`ε = 0`) optimality case of
`Papers.arxiv_2302_13550.probCostToGo_liftedPlan_le`. -/
theorem probCostToGo_liftedPlan_eq
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {γ : Measure (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1))}
    (hγ_fst : γ.fst = μ) (hγ_snd : TauCeti.Measure.IsMultiCoupling (γ.map Prod.snd) ρTail)
    {u : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → U k} (hu : AEMeasurable u γ)
    (hu_opt : ∀ᵐ p ∂γ, dpaStepCost f g V k p.1 (u p) p.2 ≤ groundCostToGo f g V k.castSucc p)
    (hγ_opt : ∫⁻ p, groundCostToGo f g V k.castSucc p ∂γ ≤
      probCostToGo f g V k.castSucc μ ρTail) :
    TauCeti.transportCost (g k) (liftedPlan u γ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ ((liftedPlan u γ).map (f k)) (fun t ↦ ρTail (tailCastSucc t)) =
      probCostToGo f g V k.castSucc μ ρTail := by
  have : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ_fst, measure_univ]⟩
  have hle := probCostToGo_liftedPlan_le hf hg hV hγ_fst hγ_snd hu (ε₁ := 0) (ε₂ := 0)
    (by simpa only [add_zero] using hu_opt) (by simpa only [add_zero] using hγ_opt)
  rw [add_zero, add_zero] at hle
  exact le_antisymm hle (probCostToGo_le f g V ((fst_liftedPlan hu).trans hγ_fst))

/-- When the multi-marginal transport plan is induced by a transport map
`T : X k.castSucc → (∀ t, R t.1)`, the lifted control plan simplifies to `liftedMapPlan u T μ`. -/
theorem probCostToGo_liftedMapPlan_le
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {T : X k.castSucc → (∀ t : TailIdx N k.castSucc, R t.1)} (hT : AEMeasurable T μ)
    (hT_marg : ∀ t : TailIdx N k.castSucc, μ.map (fun x ↦ T x t) = ρTail t)
    {u : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → U k}
    (hu : AEMeasurable u (TauCeti.graphPlan T μ)) {ε₁ ε₂ : ℝ≥0∞}
    (hu_opt : ∀ᵐ x ∂μ,
      dpaStepCost f g V k x (u (x, T x)) (T x) ≤ groundCostToGo f g V k.castSucc (x, T x) + ε₁)
    (hT_opt : ∫⁻ x, groundCostToGo f g V k.castSucc (x, T x) ∂μ ≤
      probCostToGo f g V k.castSucc μ ρTail + ε₂) :
    TauCeti.transportCost (g k) (liftedMapPlan u T μ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ ((liftedMapPlan u T μ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) ≤
      probCostToGo f g V k.castSucc μ ρTail + (ε₁ + ε₂) := by
  have hγ_fst : (TauCeti.graphPlan T μ).fst = μ := TauCeti.fst_graphPlan hT
  have hγ_snd : TauCeti.Measure.IsMultiCoupling ((TauCeti.graphPlan T μ).map Prod.snd) ρTail :=
    ⟨fun t ↦ by
      change (TauCeti.graphPlan T μ).snd.map (Function.eval t) = ρTail t
      rw [TauCeti.snd_graphPlan hT,
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply t).aemeasurable hT]
      exact hT_marg t⟩
  have hu_ae : ∀ᵐ p ∂TauCeti.graphPlan T μ,
      dpaStepCost f g V k p.1 (u p) p.2 ≤ groundCostToGo f g V k.castSucc p + ε₁ := by
    have hae := TauCeti.ae_snd_eq_graphPlan hT
    have hpull := (MeasurePreserving.quasiMeasurePreserving ⟨measurable_fst, hγ_fst⟩).ae hu_opt
    filter_upwards [hae, hpull] with p hp hle; rwa [← hp] at hle
  have hT_opt' : ∫⁻ p, groundCostToGo f g V k.castSucc p ∂TauCeti.graphPlan T μ ≤
      probCostToGo f g V k.castSucc μ ρTail + ε₂ :=
    (TauCeti.lintegral_graphPlan hT
      (aemeasurable_groundCostToGo hf hg hV k.castSucc (TauCeti.graphPlan T μ))).trans_le hT_opt
  rw [← liftedPlan_graphPlan hT hu]
  exact probCostToGo_liftedPlan_le hf hg hV hγ_fst hγ_snd hu hu_ae hT_opt'

/-- Exact (`ε = 0`) optimality case of
`Papers.arxiv_2302_13550.probCostToGo_liftedMapPlan_le`. -/
theorem probCostToGo_liftedMapPlan_eq
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k)) (hV : LowerSemiAnalytic V)
    {k : Fin N} {μ : Measure (X k.castSucc)} [IsProbabilityMeasure μ]
    {ρTail : ∀ t : TailIdx N k.castSucc, Measure (R t.1)} [∀ t, IsProbabilityMeasure (ρTail t)]
    {T : X k.castSucc → (∀ t : TailIdx N k.castSucc, R t.1)} (hT : AEMeasurable T μ)
    (hT_marg : ∀ t : TailIdx N k.castSucc, μ.map (fun x ↦ T x t) = ρTail t)
    {u : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → U k}
    (hu : AEMeasurable u (TauCeti.graphPlan T μ))
    (hu_opt : ∀ᵐ x ∂μ,
      dpaStepCost f g V k x (u (x, T x)) (T x) ≤ groundCostToGo f g V k.castSucc (x, T x))
    (hT_opt : ∫⁻ x, groundCostToGo f g V k.castSucc (x, T x) ∂μ ≤
      probCostToGo f g V k.castSucc μ ρTail) :
    TauCeti.transportCost (g k) (liftedMapPlan u T μ) (ρTail (tailHead k.castSucc)) +
        probCostToGo f g V k.succ ((liftedMapPlan u T μ).map (f k))
          (fun t ↦ ρTail (tailCastSucc t)) =
      probCostToGo f g V k.castSucc μ ρTail := by
  have hle := probCostToGo_liftedMapPlan_le hf hg hV hT hT_marg hu (ε₁ := 0) (ε₂ := 0)
    (by simpa only [add_zero] using hu_opt) (by simpa only [add_zero] using hT_opt)
  rw [add_zero, add_zero] at hle
  have huf : AEMeasurable (fun x ↦ u (x, T x)) μ := by
    have hu' := hu; rw [TauCeti.graphPlan_def] at hu'
    exact hu'.comp_aemeasurable (TauCeti.aemeasurable_prodMk_self hT)
  exact le_antisymm hle (probCostToGo_le f g V (fst_liftedMapPlan huf))

end MultiLiftedTheorems

end LiftingTheorem

/-- Measurable selection for the one-step Bellman problem (`sections/3B_MainResult.tex`,
"Measurability issues"): on Polish Borel spaces with nonempty `U k`, for any `s`-finite
measure `γ` and `ε ≠ 0`, there exists a Borel measurable `ε`-optimal feedback selector `u`. -/
theorem exists_measurable_dpaStepCost_ae_le
    {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
    [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
    [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
    [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
    [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
    [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, LowerSemiAnalytic (g j))
    (hV : LowerSemiAnalytic V) (k : Fin N) [Nonempty (U k)]
    (γ : Measure (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1))) [SFinite γ]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ u : X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1) → U k,
      Measurable u ∧
        ∀ᵐ p ∂γ, dpaStepCost f g V k p.1 (u p) p.2 ≤
          groundCostToGo f g V k.castSucc p + ε := by
  simpa only [dpaStepCost, groundCostToGo_castSucc] using
    (lowerSemiAnalytic_stageCost_add_groundCostToGo hf hg hV
      k).exists_measurable_ae_le_iInf_add γ hε

/-! ### Non-vacuity witnesses on ℝ -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: 1-step probability-space optimal control from `δ₀` to `δ₂` equals
`2`, via `probOptimalCost_dirac` and `groundOptimalCost_finOne_real`. -/
theorem probOptimalCost_finOne_real_dirac :
    probOptimalCost (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) = 2 := by
  rw [probOptimalCost_dirac_of_measurable (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (by fun_prop)]
  exact groundOptimalCost_finOne_real

/-- Non-vacuity witness on `ℝ`: the multi-marginal optimal transport reformulation of the 1-step
linear integrator from `δ₀` to `δ₂` attains `2`. -/
theorem probCostToGo_finOne_real_eq_multiTransportCost :
    multiTransportCost
        (fun q : ∀ j : Option (TailIdx 1 0), Option.elim' ℝ (fun _ : TailIdx 1 0 ↦ ℝ) j ↦
          groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
            (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
            0 ((q none : ℝ), fun t ↦ (q (some t) : ℝ)))
        (Option.rec (motive := fun j ↦ Measure (Option.elim' ℝ (fun _ : TailIdx 1 0 ↦ ℝ) j))
          (Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac (2 : ℝ))) = 2 := by
  have heq := probCostToGo_eq_multiTransportCost_of_measurable (N := 1) (X := fun _ ↦ ℝ)
    (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (f := fun _ p ↦ p.1 + p.2)
    (g := fun _ p ↦ edist p.1.2 0 ^ 2) (V := fun p ↦ edist p.1 p.2 ^ 2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (by fun_prop) 0
    (Measure.dirac (0 : ℝ)) (fun _ ↦ Measure.dirac (2 : ℝ))
  have hdirac := probCostToGo_dirac_of_measurable (N := 1) (X := fun _ ↦ ℝ)
    (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (f := fun _ p ↦ p.1 + p.2)
    (g := fun _ p ↦ edist p.1.2 0 ^ 2) (V := fun p ↦ edist p.1 p.2 ^ 2)
    (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop) (by fun_prop) 0 (0 : ℝ) (fun _ ↦ (2 : ℝ))
  exact heq.symm.trans (hdirac.trans groundCostToGo_finOne_real)

/-- Non-vacuity witness on `ℝ`: lifting the optimal feedback law `u(x, y) = (y₁ - x) / 2` along
`T x _ := 2` from `δ₀` achieves exact optimal cost `2`. -/
theorem probCostToGo_finOne_real_liftedMapPlan_eq :
    let X : Fin 2 → Type := fun _ ↦ ℝ
    let f : ∀ k : Fin 1, X k.castSucc × ℝ → X k.succ := fun _ p ↦ p.1 + p.2
    let g : ∀ k : Fin 1, (X k.castSucc × ℝ) × X k.castSucc → ℝ≥0∞ := fun _ p ↦ edist p.1.2 0 ^ 2
    let V : X (Fin.last 1) × X (Fin.last 1) → ℝ≥0∞ := fun p ↦ edist p.1 p.2 ^ 2
    let u : X (0 : Fin 1).castSucc × (TailIdx 1 (0 : Fin 1).castSucc → X (Fin.last 1)) → ℝ :=
      fun p ↦ (p.2 (tailLastIdx (0 : Fin 1).castSucc) - p.1) / 2
    let T : X (0 : Fin 1).castSucc → (TailIdx 1 (0 : Fin 1).castSucc → X (Fin.last 1)) :=
      fun _ _ ↦ 2
    TauCeti.transportCost (g 0) (liftedMapPlan u T (Measure.dirac 0)) (Measure.dirac 2) +
      probCostToGo f g V (0 : Fin 1).succ ((liftedMapPlan u T (Measure.dirac 0)).map (f 0))
        (fun _ ↦ Measure.dirac 2) = 2 := by
  intro X f g V u T
  have hopt :
      TauCeti.transportCost (g 0) (liftedMapPlan u T (Measure.dirac 0)) (Measure.dirac 2) +
        probCostToGo f g V (0 : Fin 1).succ ((liftedMapPlan u T (Measure.dirac 0)).map (f 0))
          (fun _ ↦ Measure.dirac 2) =
      probCostToGo f g V (0 : Fin 1).castSucc (Measure.dirac 0) (fun _ ↦ Measure.dirac 2) := by
    refine probCostToGo_liftedMapPlan_eq (X := X) (R := X) (U := fun _ ↦ ℝ) (f := f) (g := g)
      (V := V) (ρTail := fun _ ↦ Measure.dirac (2 : ℝ))
      (fun _ ↦ by dsimp only [X]; fun_prop)
      (fun k ↦ (by dsimp only [X, g]; fun_prop : Measurable (g k)).lowerSemiAnalytic)
      (by dsimp only [X, V]; fun_prop : Measurable V).lowerSemiAnalytic
      (measurable_const : Measurable T).aemeasurable
      (fun _ ↦ (Measure.map_const (Measure.dirac (0 : ℝ)) (2 : ℝ)).trans (by simp))
      (Measurable.aemeasurable (by dsimp only [X]; fun_prop)) ?_ ?_
    · rw [ae_dirac_eq, Filter.eventually_pure]
      have h0 : dpaStepCost f g V 0 (0 : ℝ) (u ((0 : ℝ), T (0 : ℝ))) (T (0 : ℝ)) = 2 := by
        have hu0 : u ((0 : ℝ), T (0 : ℝ)) = 1 := by norm_num [u, T]
        rw [dpaStepCost_apply, hu0]
        change g 0 ((0, 1), 2) +
          groundCostToGo f g V (Fin.last 1) (f 0 (0, 1), fun _ ↦ 2) = 2
        rw [groundCostToGo_last]
        dsimp only [f, g, V]
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]; norm_num
      dsimp only [X, f, g, V] at h0 ⊢
      rw [h0, show (0 : Fin 1).castSucc = 0 from rfl, groundCostToGo_finOne_real]
    · rw [lintegral_dirac (0 : ℝ) (fun x ↦ groundCostToGo f g V (0 : Fin 1).castSucc (x, T x))]
      exact (probCostToGo_dirac_of_measurable (N := 1) (X := X) (R := X) (U := fun _ ↦ ℝ)
        (f := f) (g := g) (V := V) (fun _ ↦ by dsimp only [X]; fun_prop)
        (fun k ↦ by dsimp only [X, g]; fun_prop) (by dsimp only [X, V]; fun_prop)
        (0 : Fin 1).castSucc (0 : ℝ) (fun _ ↦ (2 : ℝ))).ge
  have hdirac := probCostToGo_dirac_of_measurable (N := 1) (X := X) (R := X) (U := fun _ ↦ ℝ)
    (f := f) (g := g) (V := V) (fun _ ↦ by dsimp only [X]; fun_prop)
    (fun k ↦ by dsimp only [X, g]; fun_prop) (by dsimp only [X, V]; fun_prop)
    (0 : Fin 1).castSucc (0 : ℝ) (fun _ ↦ (2 : ℝ))
  exact hopt.trans (hdirac.trans groundCostToGo_finOne_real)

end Witnesses

end Papers.arxiv_2302_13550
