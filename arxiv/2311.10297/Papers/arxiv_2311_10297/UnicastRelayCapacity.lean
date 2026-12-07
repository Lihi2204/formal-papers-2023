module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v2), https://arxiv.org/abs/2311.10297v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10297.ConditionalShearerHan
public import Papers.arxiv_2311_10297.SystematicMDS
public import Papers.arxiv_2311_10297.UnicastRelayConverse
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.FinCases

/-!
# Operational Adaptive-Active Linear Achievability for Unicast Relay Networks

Operational adaptive+active non-local linear achievability constructions for Theorem 2
(`\Label{TT3}`, `\Label{Cap-1}`, `\Label{Cap-2}`) in Section 10 (`\Label{S8}`) of Masahito Hayashi,
*"Secure network coding with adaptive and active attack"* (`arXiv:2311.10297v2`, lines 836–990),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_10297.exists_code_achieving_capacityFormula1`,
  `Papers.arxiv_2311_10297.exists_code_achieving_capacityFormula2`:
  zero-error, adaptive+active secret operational codes (with and without intermediate randomness)
  attaining `N.capacityFormula1` and `N.capacityFormula2` over any prime-power alphabet `A`
  (`|A| = q = p^a`).
- `Papers.arxiv_2311_10297.UnicastRelayCode.IsLinearCode`,
  `Papers.arxiv_2311_10297.exists_linearCode_achieving_capacityFormula1`,
  `Papers.arxiv_2311_10297.exists_linearCode_achieving_capacityFormula2`:
  `A`-linear operational network codes attaining $C_1$ and $C_2$ over any finite field `A` of
  cardinality `N.q`.
- `Papers.arxiv_2311_10297.exists_nonvacuous_unicastRelayNetwork_and_linearCodes`:
  unconditional non-vacuity witness on a $2$-layer network over $\mathbb{F}_2$ attaining the
  strict separation $C_2 = 1/2 < 1 = C_1$ via linear codes.

## Source correspondence

In `Hayashi2.tex` (`\Label{S8}`, lines 836–990):
- Theorem 2 (`\Label{TT3}`, `\Label{Cap-1}`, `\Label{Cap-2}`):
  `exists_code_achieving_capacityFormula1`, `exists_code_achieving_capacityFormula2`,
  `exists_linearCode_achieving_capacityFormula1`, `exists_linearCode_achieving_capacityFormula2`.

## Formalization Notes

See `Papers/arxiv_2311_10297/README.md` and `Papers/arxiv_2311_10297/SystematicMDS.lean` for the
Lemma 6 (`\Label{L425}`) ring-carrier ($\mathbb{F}_{q^{n_{k,r}}}$ vs. $\mathbb{Z}_{q^{n_{k,r}}}$)
and identity-prefix ($m = r$) notes used in the extension-field linear layer construction.
-/

public section
noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2311_10297

/-! ### 0. Uniform-bijection secrecy, uniform rate, and zero-rate helpers -/

section UniformSecrecy

private lemma prod_natCast_inv {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, ((f i : ℕ) : ℝ≥0∞)⁻¹ = ((∏ i ∈ s, f i : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
private lemma uniform_prod_map_equiv {X Y Z : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z] (e : X ≃ Y × Z) :
    (PMF.uniformFintype X).toMeasure.map e =
      (PMF.uniformFintype Y).toMeasure.prod (PMF.uniformFintype Z).toMeasure :=
  Measure.ext_of_singleton fun ⟨y, z⟩ ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      show (e : X → Y × Z) ⁻¹' {(y, z)} = {e.symm (y, z)} by ext x; simp [e.eq_symm_apply],
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
private lemma uniform_map_fst {Y Z : Type*} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    [MeasurableSpace (Y × Z)] [DiscreteMeasurableSpace (Y × Z)]
    [MeasurableSpace Y] [DiscreteMeasurableSpace Y] :
    (PMF.uniformFintype (Y × Z)).toMeasure.map Prod.fst = (PMF.uniformFintype Y).toMeasure := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    PMF.uniformFintype_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm (Fintype.card Y : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]
private lemma jointPMF_eq_uniform {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {A : Type} {n : ℕ}
    (C : UnicastRelayCode N A n)
    (hMsg : C.msgPMF = let _ := C.fintypeMsg; let _ := C.nonemptyMsg; PMF.uniformFintype C.Msg)
    (hRand : ∀ j, C.randPMF j = let _ := C.fintypeNodeRand j; let _ := C.nonemptyNodeRand j
      PMF.uniformFintype (C.NodeRand j)) :
    let _ := C.fintypeMsg; let _ := C.nonemptyMsg; let _ := C.fintypeNodeRand
    let _ := C.nonemptyNodeRand; C.jointPMF = PMF.uniformFintype C.SampleSpace := by
  dsimp only; let _ := C.fintypeMsg; let _ := C.nonemptyMsg
  let _ := C.fintypeNodeRand; let _ := C.nonemptyNodeRand; ext ω
  rw [UnicastRelayCode.jointPMF_apply, hMsg, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  simp_rw [hRand, PMF.uniformFintype_apply]
  rw [prod_natCast_inv, ← Fintype.card_pi,
    ← ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Nat.cast_mul, ← Fintype.card_prod]
private lemma shannonEntropyRVReal_msgRV_of_uniform {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c}
    {A : Type} {n : ℕ} (C : UnicastRelayCode N A n)
    (hMsg : C.msgPMF = let _ := C.fintypeMsg; let _ := C.nonemptyMsg; PMF.uniformFintype C.Msg)
    (hRand : ∀ j, C.randPMF j = let _ := C.fintypeNodeRand j; let _ := C.nonemptyNodeRand j
      PMF.uniformFintype (C.NodeRand j)) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
    let _ : MeasurableSpace C.Msg := ⊤
    shannonEntropyRVReal C.msgRV C.measure = Real.log (Fintype.card C.Msg : ℝ) := by
  dsimp only; let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ := C.nonemptyMsg; let _ := C.fintypeNodeRand; let _ := C.nonemptyNodeRand
  let _ : MeasurableSpace C.Msg := ⊤
  rw [shannonEntropyRVReal_def, UnicastRelayCode.msgRV_def, UnicastRelayCode.measure_def,
    jointPMF_eq_uniform C hMsg hRand, uniform_map_fst, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype C.Msg)).mpr rfl]
private lemma rate_of_uniform {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {A : Type} {n : ℕ}
    (C : UnicastRelayCode N A n)
    (hMsg : C.msgPMF = let _ := C.fintypeMsg; let _ := C.nonemptyMsg; PMF.uniformFintype C.Msg)
    (hRand : ∀ j, C.randPMF j = let _ := C.fintypeNodeRand j; let _ := C.nonemptyNodeRand j
      PMF.uniformFintype (C.NodeRand j)) :
    let _ := C.fintypeMsg; C.rate = (Real.log (Fintype.card C.Msg : ℝ) / Real.log 2) / (n : ℝ) := by
  dsimp only; let _ := C.fintypeMsg; rw [UnicastRelayCode.rate_def]
  exact congrArg (fun x : ℝ ↦ (x / Real.log 2) / (n : ℝ))
    (shannonEntropyRVReal_msgRV_of_uniform C hMsg hRand)
private lemma condEntropyRVReal_eq_of_uniform_equiv {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c}
    {A : Type} {n : ℕ} (C : UnicastRelayCode N A n)
    (hMsg : C.msgPMF = let _ := C.fintypeMsg; let _ := C.nonemptyMsg; PMF.uniformFintype C.Msg)
    (hRand : ∀ j, C.randPMF j = let _ := C.fintypeNodeRand j; let _ := C.nonemptyNodeRand j
      PMF.uniformFintype (C.NodeRand j))
    {Obs Act : Type} [Fintype Obs] [MeasurableSpace Obs] [DiscreteMeasurableSpace Obs]
    [Finite Act] [Nonempty Act] [MeasurableSpace Act] [DiscreteMeasurableSpace Act]
    (obsRV : C.SampleSpace → Obs) (actRV : C.SampleSpace → Act)
    (extract : Obs → Act) (recon : Act → Obs)
    (hExt : ∀ ω, extract (obsRV ω) = actRV ω) (hRec : ∀ ω, recon (actRV ω) = obsRV ω)
    (e : C.SampleSpace ≃ C.Msg × Act) (he : ∀ ω, e ω = (ω.1, actRV ω)) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
    let _ : MeasurableSpace C.Msg := ⊤
    condEntropyRVReal C.msgRV obsRV C.measure = shannonEntropyRVReal C.msgRV C.measure := by
  dsimp only; let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ := C.nonemptyMsg; let _ := C.fintypeNodeRand; let _ := C.nonemptyNodeRand
  let _ : MeasurableSpace C.Msg := ⊤; let _ := Fintype.ofFinite Act
  have _ := C.isProbabilityMeasure_measure
  have h1 : condEntropyRVReal C.msgRV obsRV C.measure =
      condEntropyRVReal C.msgRV actRV C.measure := le_antisymm
    (by have := condEntropyRVReal_le_comp_right (U := C.msgRV) (V := obsRV) (P := C.measure)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (h := extract) Measurable.of_discrete
        rwa [show extract ∘ obsRV = actRV from funext hExt] at this)
    (by have := condEntropyRVReal_le_comp_right (U := C.msgRV) (V := actRV) (P := C.measure)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (h := recon) Measurable.of_discrete
        rwa [show recon ∘ actRV = obsRV from funext hRec] at this)
  rw [shannonEntropyRVReal_msgRV_of_uniform C hMsg hRand, h1, condEntropyRVReal_def,
    show (fun ω : C.SampleSpace ↦ (C.msgRV ω, actRV ω)) = e from
      funext fun ω ↦ by rw [UnicastRelayCode.msgRV_apply, he ω],
    UnicastRelayCode.measure_def, jointPMF_eq_uniform C hMsg hRand,
    uniform_prod_map_equiv e, condEntropyReal_prod, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype C.Msg)).mpr rfl]
private lemma exists_zero_rate_code {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) (A : Type)
    [Fintype A] [Nonempty A] :
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ C.rate = 0 := by
  let a₀ : A := Classical.arbitrary A
  let C : UnicastRelayCode N A 1 :=
    ⟨Unit, inferInstance, inferInstance, fun _ ↦ Unit, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      PMF.pure (), fun _ ↦ PMF.pure (), fun _ _ _ _ ↦ a₀, fun _ _ _ _ _ _ ↦ a₀, fun _ ↦ ()⟩
  have hconst : C.msgRV = fun _ : C.SampleSpace ↦ () := funext fun _ ↦ rfl
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  have _ := C.isProbabilityMeasure_measure
  refine ⟨1, Nat.one_pos, C, ?_, ?_, ?_, ?_⟩
  · rw [UnicastRelayCode.noIntermediateRand_iff]; intro _ _; infer_instance
  · rw [UnicastRelayCode.isCorrect_iff]; intro _ _; rfl
  · rw [UnicastRelayCode.isAdaptiveActiveSecret_iff]; dsimp only; intro _
    rw [hconst, condEntropyRVReal_const_left () Measurable.of_discrete.aemeasurable,
      shannonEntropyRVReal_const]
  · rw [UnicastRelayCode.rate_def]; dsimp only; rw [hconst, shannonEntropyRVReal_const]; norm_num
end UniformSecrecy

/-! ### 1. Extension field setup over any prime-power alphabet -/
section ExtensionField
private lemma exists_extField_data {c p a : ℕ} [Fact p.Prime] (N : UnicastRelayNetwork c)
    (ha : 0 < a) (hq : N.q = p ^ a) (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ (dExt : ℕ) (_ : 0 < dExt) (K : Type) (_ : Field K) (_ : Fintype K)
      (_ : K ≃ (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K),
      ∀ j : Fin c, Function.Injective (α j) := by
  let dExt : ℕ := Finset.univ.sup N.k + 1
  have hdExt : 0 < dExt := Nat.succ_pos _
  have hpos : 0 < a * dExt := Nat.mul_pos ha hdExt
  let _ : NeZero (a * dExt) := ⟨hpos.ne'⟩
  let K : Type := GaloisField p (a * dExt); let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = N.q ^ dExt := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (a * dExt) hpos.ne', pow_mul, ← hq]
  have hcardFun : Fintype.card (Fin dExt → A) = N.q ^ dExt := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardA]
  have hexEmb : ∀ j : Fin c, ∃ αj : Fin (N.k j) → K, Function.Injective αj := fun j ↦ by
    have hkj : N.k j < dExt := Nat.lt_succ_of_le (Finset.le_sup (f := N.k) (Finset.mem_univ j))
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (N.k j)) (β := K) <| by
      rw [Fintype.card_fin, hcardK]
      exact (hkj.trans (Nat.lt_two_pow_self (n := dExt))).le.trans (Nat.pow_le_pow_left N.hq dExt)
    exact ⟨emb, emb.injective⟩
  obtain ⟨α, hα⟩ := Classical.axiomOfChoice hexEmb
  exact ⟨dExt, hdExt, K, inferInstance, inferInstance,
    Fintype.equivOfCardEq (hcardK.trans hcardFun.symm), α, hα⟩
private lemma capacityFormula1_eq_zero_of_exists_eq {c : ℕ} [NeZero c]
    (N : UnicastRelayNetwork c) {j₀ : Fin c} (h0 : N.r j₀ = N.k j₀) : N.capacityFormula1 = 0 :=
  le_antisymm ((N.capacityFormula1_le_layerRate1 j₀).trans_eq
    (by rw [UnicastRelayNetwork.layerRate1_def, h0, Nat.sub_self, Nat.cast_zero, mul_zero]))
    N.capacityFormula1_nonneg
private lemma capacityFormula2_eq_zero_of_exists_eq {c : ℕ} [NeZero c]
    (N : UnicastRelayNetwork c) {j₀ : Fin c} (h0 : N.r j₀ = N.k j₀) : N.capacityFormula2 = 0 :=
  le_antisymm (N.capacityFormula2_le_capacityFormula1.trans_eq
    (capacityFormula1_eq_zero_of_exists_eq N h0)) N.capacityFormula2_nonneg
end ExtensionField

/-! ### 2. Operational adaptive+active linear achievability for $C_1$ -/

section AchievabilityC1

variable {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c)

private def mC1 : ℕ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin c ↦ N.k j - N.r j)
private lemma mC1_le (j : Fin c) : mC1 N ≤ N.k j - N.r j := Finset.inf'_le _ (Finset.mem_univ j)

private lemma capacityFormula1_eq_mC1_mul :
    N.capacityFormula1 = (mC1 N : ℝ) * (Real.log (N.q : ℝ) / Real.log 2) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin c ↦ N.k j - N.r j)
    exact (N.capacityFormula1_le_layerRate1 j₀).trans_eq
      (by rw [UnicastRelayNetwork.layerRate1_def, mC1, hj₀]; ring)
  · rw [UnicastRelayNetwork.capacityFormula1_def, Finset.le_inf'_iff]; intro j _
    rw [UnicastRelayNetwork.layerRate1_def, mul_comm (mC1 N : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mC1_le N j)) N.log2_q_pos.le

private def padC1 {K : Type} [Zero K] (j : Fin c) (u : Fin (mC1 N) → K) :
    Fin (N.k j - N.r j) → K := fun i ↦ if h : i.val < mC1 N then u ⟨i.val, h⟩ else 0
private def unpadC1 {K : Type} (j : Fin c) (v : Fin (N.k j - N.r j) → K) : Fin (mC1 N) → K :=
  fun i ↦ v ⟨i.val, lt_of_lt_of_le i.isLt (mC1_le N j)⟩
private lemma unpadC1_padC1 {K : Type} [Zero K] (j : Fin c) (u : Fin (mC1 N) → K) :
    unpadC1 N j (padC1 N j u) = u := by ext i; simp [unpadC1, padC1, i.isLt]

variable {A : Type} {dExt : ℕ} {K : Type} [Field K]
variable (eK : K ≃ (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K)

private abbrev codeC1 [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j) :
    UnicastRelayCode N A dExt where
  Msg := Fin (mC1 N) → K; fintypeMsg := inferInstance; nonemptyMsg := inferInstance
  NodeRand := fun j ↦ Fin (N.r j) → K; fintypeNodeRand := fun _ ↦ inferInstance
  nonemptyNodeRand := fun _ ↦ inferInstance
  msgPMF := PMF.uniformFintype (Fin (mC1 N) → K)
  randPMF := fun j ↦ PMF.uniformFintype (Fin (N.r j) → K)
  srcEnc := fun m l₀ e ↦ eK (unicastLayerLinearEncode (hkr 0) (α 0) (padC1 N 0 m) l₀ e)
  relayEnc := fun j _ yPrev l e ↦
    let jP : Fin c := ⟨j.val - 1, by omega⟩
    let mP := unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP) (fun e' ↦ eK.symm (yPrev e')))
    eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j mP) l e)
  dec := fun yLast ↦
    let jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
    unpadC1 N jL (unicastLayerLinearDecode (hkr jL) (α jL) (fun e' ↦ eK.symm (yLast e')))

private lemma codeC1_isCorrect [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) : (codeC1 N eK α hkr).IsCorrect := by
  rw [UnicastRelayCode.isCorrect_iff]; intro ⟨m, r⟩ _
  have hsig : ∀ (k : ℕ) (hk : k < c), (codeC1 N eK α hkr).layerSignal m r ⟨k, hk⟩ =
      fun e ↦ eK (unicastLayerLinearEncode (hkr ⟨k, hk⟩) (α ⟨k, hk⟩)
        (padC1 N ⟨k, hk⟩ m) (r ⟨k, hk⟩) e) := by
    intro k; induction k with
    | zero => intro hk; rw [show (⟨0, hk⟩ : Fin c) = 0 from rfl, UnicastRelayCode.layerSignal_zero]
    | succ k ih =>
        intro hk; rw [UnicastRelayCode.layerSignal_succ, ih (Nat.lt_of_succ_lt hk)]; ext e t
        simp_rw [Equiv.symm_apply_apply]
        change eK (unicastLayerLinearEncode _ _ (padC1 N _ (unpadC1 N ⟨k, Nat.lt_of_succ_lt hk⟩
          (unicastLayerLinearDecode (hkr _) (α _)
            (unicastLayerLinearEncode (hkr _) (α _) _ _)))) _ e) t = _
        rw [unicastLayerLinearDecode_encode (hkr _) (hα _), unpadC1_padC1]
  change unpadC1 N ⟨c - 1, _⟩ (unicastLayerLinearDecode (hkr _) (α _)
    (fun e' ↦ eK.symm ((codeC1 N eK α hkr).layerSignal m r ⟨c - 1, _⟩ e'))) = m
  rw [hsig (c - 1) (Nat.sub_lt (NeZero.pos c) Nat.one_pos)]; simp_rw [Equiv.symm_apply_apply]
  change unpadC1 N _ (unicastLayerLinearDecode (hkr _) (α _)
    (unicastLayerLinearEncode (hkr _) (α _) _ _)) = m
  rw [unicastLayerLinearDecode_encode (hkr _) (hα _), unpadC1_padC1]

private def invC1Pair (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) (atk : UnicastAdaptiveActiveAttack N A dExt)
    (m : Fin (mC1 N) → K) (z : ∀ j : Fin c, Fin (N.r j) → Fin dExt → A) (j : Fin c) :
    (Fin (N.r j) → K) × (Fin (N.k j) → Fin dExt → A) :=
  let prevObs : (i : Fin c) → i < j → (Fin (N.r i) → Fin dExt → A) := fun i _ ↦ z i
  let s := atk.select j prevObs
  let mCur : Fin (mC1 N) → K :=
    if hj : 0 < j.val then
      let jP : Fin c := ⟨j.val - 1, by omega⟩
      unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
        (fun e' ↦ eK.symm ((invC1Pair hkr hα atk m z jP).2 e')))
    else m
  let l := (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
    (hkr j) (hα j) (atk.select_inj j prevObs) (padC1 N j mCur))).symm (fun u ↦ eK.symm (z j u))
  let raw e := eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j mCur) l e)
  (l, fun e ↦ if h : ∃ u, s u = e then atk.modify j prevObs (z j) h.choose else raw e)
termination_by j.val

private lemma invC1Pair_zero (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) (atk : UnicastAdaptiveActiveAttack N A dExt)
    (m : Fin (mC1 N) → K) (z : ∀ j : Fin c, Fin (N.r j) → Fin dExt → A) :
    let prevObs : (i : Fin c) → i < 0 → (Fin (N.r i) → Fin dExt → A) := fun i _ ↦ z i
    let s := atk.select 0 prevObs
    let l := (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
      (hkr 0) (hα 0) (atk.select_inj 0 prevObs) (padC1 N 0 m))).symm (fun u ↦ eK.symm (z 0 u))
    let raw e := eK (unicastLayerLinearEncode (hkr 0) (α 0) (padC1 N 0 m) l e)
    invC1Pair N eK α hkr hα atk m z 0 =
      (l, fun e ↦ if h : ∃ u, s u = e then atk.modify 0 prevObs (z 0) h.choose else raw e) := by
  dsimp only; conv_lhs => rw [invC1Pair]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte]

private lemma invC1Pair_succ (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) (atk : UnicastAdaptiveActiveAttack N A dExt)
    (m : Fin (mC1 N) → K) (z : ∀ j : Fin c, Fin (N.r j) → Fin dExt → A)
    {k : ℕ} (hk : k + 1 < c) :
    let j : Fin c := ⟨k + 1, hk⟩
    let jP : Fin c := ⟨k, Nat.lt_of_succ_lt hk⟩
    let prevObs : (i : Fin c) → i < j → (Fin (N.r i) → Fin dExt → A) := fun i _ ↦ z i
    let s := atk.select j prevObs
    let mCur := unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
      (fun e' ↦ eK.symm ((invC1Pair N eK α hkr hα atk m z jP).2 e')))
    let l := (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
      (hkr j) (hα j) (atk.select_inj j prevObs) (padC1 N j mCur))).symm (fun u ↦ eK.symm (z j u))
    let raw e := eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j mCur) l e)
    invC1Pair N eK α hkr hα atk m z j =
      (l, fun e ↦ if h : ∃ u, s u = e then atk.modify j prevObs (z j) h.choose else raw e) := by
  dsimp only; conv_lhs => rw [invC1Pair]
  simp only [Nat.succ_pos, ↓reduceDIte]; rfl

private lemma codeC1_isAdaptiveActiveSecret [Fintype K] [Fintype A] [Nonempty A]
    (hkr : ∀ j : Fin c, N.r j < N.k j) (hα : ∀ j : Fin c, Function.Injective (α j)) :
    (codeC1 N eK α hkr).IsAdaptiveActiveSecret := by
  rw [UnicastRelayCode.isAdaptiveActiveSecret_iff]; dsimp only; intro atk
  let _ : MeasurableSpace (codeC1 N eK α hkr).SampleSpace := ⊤
  let _ : MeasurableSpace (codeC1 N eK α hkr).Msg := ⊤; let _ : MeasurableSpace A := ⊤
  let Obs := ∀ j : Fin c, Fin (N.r j) → Fin dExt → A
  let obsRV : (codeC1 N eK α hkr).SampleSpace → Obs :=
    fun ω j ↦ (codeC1 N eK α hkr).attackObs atk ω.1 ω.2 j
  have hleft : ∀ (m : Fin (mC1 N) → K) (r : ∀ j : Fin c, Fin (N.r j) → K) (k : ℕ) (hk : k < c),
      let z := (codeC1 N eK α hkr).attackObs atk m r
      (invC1Pair N eK α hkr hα atk m z ⟨k, hk⟩).1 = r ⟨k, hk⟩ ∧
      (invC1Pair N eK α hkr hα atk m z ⟨k, hk⟩).2 =
        (codeC1 N eK α hkr).attackDelivered atk m r ⟨k, hk⟩ := by
    intro m r k; induction k with
    | zero =>
        intro hk; set z := (codeC1 N eK α hkr).attackObs atk m r
        change (invC1Pair N eK α hkr hα atk m z 0).1 = r 0 ∧
          (invC1Pair N eK α hkr hα atk m z 0).2 = (codeC1 N eK α hkr).attackDelivered atk m r 0
        rw [invC1Pair_zero]
        set bij := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
          (hkr 0) (hα 0) (atk.select_inj 0 (fun i _ ↦ z i)) (padC1 N 0 m))
        have hl : bij.symm (fun u ↦ eK.symm (z 0 u)) = r 0 := by
          apply bij.injective; rw [Equiv.apply_symm_apply]; ext u
          change eK.symm ((codeC1 N eK α hkr).attackObs atk m r 0 u) = _
          rw [(codeC1 N eK α hkr).attackObs_zero]; exact eK.symm_apply_apply _
        exact ⟨hl, by ext e t; rw [(codeC1 N eK α hkr).attackDelivered_zero]; dsimp only
                      rw [hl]⟩
    | succ k ih =>
        intro hk; set z := (codeC1 N eK α hkr).attackObs atk m r
        obtain ⟨_, ihD⟩ := ih (Nat.lt_of_succ_lt hk)
        dsimp only; rw [invC1Pair_succ N eK α hkr hα atk m z hk]
        set j : Fin c := ⟨k + 1, hk⟩; set jP : Fin c := ⟨k, Nat.lt_of_succ_lt hk⟩
        set mCur := unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
          (fun e' ↦ eK.symm ((invC1Pair N eK α hkr hα atk m z jP).2 e')))
        set bij := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
          (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ z i)) (padC1 N j mCur))
        have hl : bij.symm (fun u ↦ eK.symm (z j u)) = r j := by
          apply bij.injective; rw [Equiv.apply_symm_apply]; ext u
          change eK.symm ((codeC1 N eK α hkr).attackObs atk m r j u) = _
          rw [(codeC1 N eK α hkr).attackObs_succ atk m r hk]
          change eK.symm (eK (unicastLayerLinearEncode (hkr j) (α j)
            (padC1 N j (unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
              (fun e' ↦ eK.symm ((codeC1 N eK α hkr).attackDelivered atk m r jP e')))))
            (r j) _)) = _
          rw [eK.symm_apply_apply, ← ihD]; rfl
        refine ⟨hl, ?_⟩; ext e t; rw [(codeC1 N eK α hkr).attackDelivered_succ atk m r hk e]
        dsimp only
        change (if h : ∃ u, _ = e then _ else
          eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j mCur)
            (bij.symm fun u ↦ eK.symm (z j u)) e)) t =
          (if h : ∃ u, _ = e then _ else
            eK (unicastLayerLinearEncode (hkr j) (α j)
              (padC1 N j (unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
                (fun e' ↦ eK.symm ((codeC1 N eK α hkr).attackDelivered atk m r jP e')))))
              (r j) e)) t
        rw [hl, ← ihD]
  have hright : ∀ (m : Fin (mC1 N) → K) (z : Obs) (k : ℕ) (i : Fin c) (_ : i.val < k),
      let r : ∀ j : Fin c, Fin (N.r j) → K := fun j ↦ (invC1Pair N eK α hkr hα atk m z j).1
      (codeC1 N eK α hkr).attackObs atk m r i = z i ∧
      (codeC1 N eK α hkr).attackDelivered atk m r i = (invC1Pair N eK α hkr hα atk m z i).2 := by
    intro m z k; induction k with
    | zero => intro i hi; omega
    | succ k ih =>
        intro i hi
        set r : ∀ j : Fin c, Fin (N.r j) → K := fun j ↦ (invC1Pair N eK α hkr hα atk m z j).1
        rcases i with ⟨_ | j, hj⟩
        · change (codeC1 N eK α hkr).attackObs atk m r 0 = z 0 ∧
            (codeC1 N eK α hkr).attackDelivered atk m r 0 = (invC1Pair N eK α hkr hα atk m z 0).2
          have hprev : (fun (a : Fin c) (_ : a < 0) ↦ (codeC1 N eK α hkr).attackObs atk m r a) =
              fun a _ ↦ z a := funext fun a ↦ funext fun ha ↦ False.elim (Fin.not_lt_zero a ha)
          have hobs0 : (codeC1 N eK α hkr).attackObs atk m r 0 = z 0 := by
            ext u t; rw [(codeC1 N eK α hkr).attackObs_zero, hprev]
            change eK (unicastLayerLinearEncode (hkr 0) (α 0) (padC1 N 0 m)
              (invC1Pair N eK α hkr hα atk m z 0).1 _) t = z 0 u t
            rw [invC1Pair_zero]
            set bij := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
              (hkr 0) (hα 0) (atk.select_inj 0 (fun a _ ↦ z a)) (padC1 N 0 m))
            change eK (bij (bij.symm (fun u ↦ eK.symm (z 0 u))) u) t = z 0 u t
            rw [congrFun (bij.apply_symm_apply _) u, eK.apply_symm_apply]
          refine ⟨hobs0, ?_⟩
          ext e t; rw [(codeC1 N eK α hkr).attackDelivered_zero, hprev, hobs0]
          dsimp only [r]; rw [invC1Pair_zero]
        · set iF : Fin c := ⟨j + 1, hj⟩; dsimp only [iF] at hi
          have hprev : (fun (a : Fin c) (_ : a < iF) ↦ (codeC1 N eK α hkr).attackObs atk m r a) =
              fun a _ ↦ z a := funext fun a ↦ funext fun ha ↦
            (ih a (by change a.val < j + 1 at ha; omega)).1
          have ihD := (ih ⟨j, Nat.lt_of_succ_lt hj⟩ (by dsimp; omega)).2
          have hobsj : (codeC1 N eK α hkr).attackObs atk m r iF = z iF := by
            ext u t; rw [(codeC1 N eK α hkr).attackObs_succ atk m r hj, hprev, ihD]
            set jP : Fin c := ⟨j, Nat.lt_of_succ_lt hj⟩
            set mCur := unpadC1 N jP (unicastLayerLinearDecode (hkr jP) (α jP)
              (fun e' ↦ eK.symm ((invC1Pair N eK α hkr hα atk m z jP).2 e')))
            change eK (unicastLayerLinearEncode (hkr iF) (α iF) (padC1 N iF mCur)
              (invC1Pair N eK α hkr hα atk m z iF).1 _) t = z iF u t
            rw [invC1Pair_succ N eK α hkr hα atk m z hj]
            set bij := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
              (hkr iF) (hα iF) (atk.select_inj iF (fun a _ ↦ z a)) (padC1 N iF mCur))
            change eK (bij (bij.symm (fun u ↦ eK.symm (z iF u))) u) t = z iF u t
            rw [congrFun (bij.apply_symm_apply _) u, eK.apply_symm_apply]
          refine ⟨hobsj, ?_⟩
          ext e t; rw [(codeC1 N eK α hkr).attackDelivered_succ atk m r hj e]
          dsimp only [r]; rw [hprev, hobsj, ihD, invC1Pair_succ N eK α hkr hα atk m z hj]
          rfl
  let e : (codeC1 N eK α hkr).SampleSpace ≃ (codeC1 N eK α hkr).Msg × Obs :=
    { toFun := fun ω ↦ (ω.1, obsRV ω)
      invFun := fun p ↦ (p.1, fun j ↦ (invC1Pair N eK α hkr hα atk p.1 p.2 j).1)
      left_inv := fun ⟨m, r⟩ ↦ Prod.ext rfl (funext fun ⟨k, hk⟩ ↦ (hleft m r k hk).1)
      right_inv := fun ⟨m, z⟩ ↦ Prod.ext rfl (funext fun j ↦ (hright m z c j j.isLt).1) }
  exact condEntropyRVReal_eq_of_uniform_equiv (codeC1 N eK α hkr) rfl (fun _ ↦ rfl)
    obsRV obsRV id id (fun _ ↦ rfl) (fun _ ↦ rfl) e (fun _ ↦ rfl)

private lemma codeC1_rate [Fintype K] [Fintype A] (hcardA : Fintype.card A = N.q) (hdExt : 0 < dExt)
    (hkr : ∀ j : Fin c, N.r j < N.k j) : (codeC1 N eK α hkr).rate = N.capacityFormula1 := by
  have hcardK : Fintype.card K = N.q ^ dExt := by
    rw [Fintype.card_congr eK, Fintype.card_fun, Fintype.card_fin, hcardA]
  rw [rate_of_uniform (codeC1 N eK α hkr) rfl (fun _ ↦ rfl), capacityFormula1_eq_mC1_mul]
  change (Real.log (Fintype.card (Fin (mC1 N) → K) : ℝ) / Real.log 2) / (dExt : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, hcardK, ← pow_mul, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul]
  have hd_ne : (dExt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdExt.ne'
  field_simp [hd_ne]

end AchievabilityC1

/-- **Operational Achievability of $C_1$**: over any prime-power alphabet `A` of cardinality
$q = p^a$, there exists a zero-error, adaptive+active secret $n$-shot operational code ($n > 0$)
attaining rate `N.capacityFormula1`. -/
theorem exists_code_achieving_capacityFormula1 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧ C.rate = N.capacityFormula1 := by
  have _ : Nonempty A := Fintype.card_pos_iff.mp (by rw [hcardA]; have := N.hq; omega)
  by_cases hkr : ∀ j : Fin c, N.r j < N.k j
  · obtain ⟨dExt, hdExt, K, _, _, eK, α, hα⟩ := exists_extField_data N ha hq A hcardA
    exact ⟨dExt, hdExt, codeC1 N eK α hkr, codeC1_isCorrect N eK α hkr hα,
      codeC1_isAdaptiveActiveSecret N eK α hkr hα, codeC1_rate N eK α hcardA hdExt hkr⟩
  · push Not at hkr; obtain ⟨j₀, hj₀⟩ := hkr
    rw [capacityFormula1_eq_zero_of_exists_eq N (le_antisymm (N.r_le_k j₀) hj₀)]
    obtain ⟨n, hn, C, _, hc, hs, hr⟩ := exists_zero_rate_code N A
    exact ⟨n, hn, C, hc, hs, hr⟩

/-! ### 3. Operational adaptive+active linear achievability for $C_2$ -/

section AchievabilityC2

variable {c : ℕ} (N : UnicastRelayNetwork c)

private def mMsgC2 : ℕ := ∏ m : Fin c, (N.k m - N.r m)

private def tBlockC2 (j : Fin c) : ℕ :=
  (∏ m ∈ Finset.univ.filter (· < j), (N.k m - N.r m)) * (∏ m ∈ Finset.univ.filter (j < ·), N.k m)

private lemma tBlockC2_pos (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c) : 0 < tBlockC2 N j :=
  Nat.mul_pos (Finset.prod_pos fun m _ ↦ Nat.sub_pos_of_lt (hkr m))
    (Finset.prod_pos fun m _ ↦ N.k_pos m)

private lemma tBlockC2_pred_mul_sub (j : Fin c) (hj : 0 < j.val) :
    let jP : Fin c := ⟨j.val - 1, by omega⟩
    tBlockC2 N jP * (N.k jP - N.r jP) = tBlockC2 N j * N.k j := by
  dsimp only [tBlockC2]; set jP : Fin c := ⟨j.val - 1, by omega⟩
  have hlt : Finset.univ.filter (· < j) = insert jP (Finset.univ.filter (· < jP)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, jP]; omega
  have hgt : Finset.univ.filter (jP < ·) = insert j (Finset.univ.filter (j < ·)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, jP]; omega
  rw [hlt, hgt, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]; ring

variable [NeZero c]

private def tMaxC2 : ℕ := Finset.univ.sup' Finset.univ_nonempty (tBlockC2 N)
private lemma tBlockC2_le_tMaxC2 (j : Fin c) : tBlockC2 N j ≤ tMaxC2 N :=
  Finset.le_sup' (tBlockC2 N) (Finset.mem_univ j)
private lemma tMaxC2_pos (hkr : ∀ j : Fin c, N.r j < N.k j) : 0 < tMaxC2 N :=
  lt_of_lt_of_le (tBlockC2_pos N hkr 0) (tBlockC2_le_tMaxC2 N 0)

private lemma tBlockC2_last_mul_sub :
    let jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
    tBlockC2 N jL * (N.k jL - N.r jL) = mMsgC2 N := by
  dsimp only [tBlockC2, mMsgC2]; set jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
  have hempty : Finset.univ.filter (jL < ·) = ∅ := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, Fin.lt_def, jL]; omega
  have huniv : insert jL (Finset.univ.filter (· < jL)) = Finset.univ := by
    ext m; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.ext_iff, Fin.lt_def, jL]; omega
  rw [hempty, Finset.prod_empty, mul_one, mul_comm,
    ← Finset.prod_insert (a := jL) (f := fun m : Fin c ↦ N.k m - N.r m) (by simp), huniv]

omit [NeZero c] in
private lemma mMsgC2_div_tBlockC2 (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c) :
    ((mMsgC2 N : ℝ) / (tBlockC2 N j : ℝ)) * (Real.log (N.q : ℝ) / Real.log 2) = N.layerRate2 j := by
  have hmSplit : mMsgC2 N = (∏ m ∈ Finset.univ.filter (· < j), (N.k m - N.r m)) *
      (N.k j - N.r j) * (∏ m ∈ Finset.univ.filter (j < ·), (N.k m - N.r m)) := by
    dsimp only [mMsgC2]; rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ≤ j)]
    have hle : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
      ext m; simp [le_iff_eq_or_lt]
    have hgt : Finset.univ.filter (fun m : Fin c ↦ ¬ m ≤ j) = Finset.univ.filter (j < ·) := by
      ext m; simp [not_le]
    rw [hle, hgt, Finset.prod_insert (by simp)]; ring
  have hpre_ne : ((∏ m ∈ Finset.univ.filter (· < j), (N.k m - N.r m) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun m _ ↦ Nat.sub_pos_of_lt (hkr m)).ne'
  have hsuf_ne : ((∏ m ∈ Finset.univ.filter (j < ·), N.k m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun m _ ↦ N.k_pos m).ne'
  push_cast at hpre_ne hsuf_ne
  have hdiv : (mMsgC2 N : ℝ) / (tBlockC2 N j : ℝ) = ((N.k j - N.r j : ℕ) : ℝ) *
      ∏ m ∈ Finset.univ.filter (fun m : Fin c ↦ j < m), N.layerFactor m := by
    rw [hmSplit]; dsimp only [tBlockC2]
    simp_rw [UnicastRelayNetwork.layerFactor_def, Finset.prod_div_distrib]
    push_cast; field_simp [hpre_ne, hsuf_ne]
  rw [hdiv, UnicastRelayNetwork.layerRate2_def, UnicastRelayNetwork.layerRate1_def]; ring

private lemma mMsgC2_div_tMaxC2 (hkr : ∀ j : Fin c, N.r j < N.k j) :
    ((mMsgC2 N : ℝ) / (tMaxC2 N : ℝ)) * (Real.log (N.q : ℝ) / Real.log 2) =
      N.capacityFormula2 := by
  refine le_antisymm ?_ ?_
  · rw [UnicastRelayNetwork.capacityFormula2_def, Finset.le_inf'_iff]; intro j _
    rw [← mMsgC2_div_tBlockC2 N hkr j]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (tBlockC2_pos N hkr j)) (Nat.cast_le.mpr (tBlockC2_le_tMaxC2 N j)))
      N.log2_q_pos.le
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (tBlockC2 N)
    exact (N.capacityFormula2_le_layerRate2 j₀).trans_eq
      (by rw [← mMsgC2_div_tBlockC2 N hkr j₀, tMaxC2, hj₀])

private def curryLinEquiv (K α β : Type*) [Semiring K] : (α → β → K) ≃ₗ[K] (α × β → K) :=
  { toFun := fun f p ↦ f p.1 p.2, invFun := fun g a b ↦ g (a, b),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def sumProdLinEquiv (K α β : Type*) [Semiring K] :
    (α ⊕ β → K) ≃ₗ[K] (α → K) × (β → K) :=
  { toFun := fun f ↦ (f ∘ Sum.inl, f ∘ Sum.inr), invFun := fun p ↦ Sum.elim p.1 p.2,
    left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def reindexLinEquiv (K : Type*) [Semiring K] {α β : Type*} (e : α ≃ β) :
    (α → K) ≃ₗ[K] (β → K) :=
  { toFun := fun f ↦ f ∘ e.symm, invFun := fun g ↦ g ∘ e,
    left_inv := fun f ↦ funext fun a ↦ congrArg f (e.symm_apply_apply a),
    right_inv := fun g ↦ funext fun b ↦ congrArg g (e.apply_symm_apply b),
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable {A : Type} {dExt : ℕ} {K : Type} [Field K]
variable (eK : K ≃ (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K)

private abbrev PayloadC2 (K : Type) (j : Fin c) : Type :=
  Fin (tBlockC2 N j) → Fin (N.k j - N.r j) → K
private abbrev MaskC2 (K : Type) (j : Fin c) : Type := Fin (tBlockC2 N j) → Fin (N.r j) → K

private def splitPayload (j : Fin c) (hj : 0 < j.val) :
    PayloadC2 N K ⟨j.val - 1, by omega⟩ ≃ₗ[K] PayloadC2 N K j × MaskC2 N K j :=
  let jP : Fin c := ⟨j.val - 1, by omega⟩
  have hcard : Fintype.card (Fin (tBlockC2 N jP) × Fin (N.k jP - N.r jP)) =
      Fintype.card ((Fin (tBlockC2 N j) × Fin (N.k j - N.r j)) ⊕
        (Fin (tBlockC2 N j) × Fin (N.r j))) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [tBlockC2_pred_mul_sub N j hj, ← Nat.mul_add, Nat.sub_add_cancel (N.r_le_k j)]
  ((curryLinEquiv K _ _).trans (reindexLinEquiv K (Fintype.equivOfCardEq hcard))).trans
    ((sumProdLinEquiv K _ _).trans
      ((curryLinEquiv K _ _).symm.prodCongr (curryLinEquiv K _ _).symm))

private def lastPayloadEquiv :
    PayloadC2 N K ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ ≃ₗ[K] (Fin (mMsgC2 N) → K) :=
  have hcard : Fintype.card (Fin (tBlockC2 N ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) ×
      Fin (N.k ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ -
        N.r ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩)) = Fintype.card (Fin (mMsgC2 N)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact tBlockC2_last_mul_sub N
  (curryLinEquiv K _ _).trans (reindexLinEquiv K (Fintype.equivOfCardEq hcard))

private def packPayload (m : Fin (mMsgC2 N) → K) (L : ∀ j : Fin c, MaskC2 N K j) (j : Fin c) :
    PayloadC2 N K j :=
  if hj : j.val + 1 < c then
    (splitPayload N ⟨j.val + 1, hj⟩ (Nat.succ_pos j.val)).symm
      (packPayload m L ⟨j.val + 1, hj⟩, L ⟨j.val + 1, hj⟩)
  else
    (Fin.ext (by have := j.isLt; have := NeZero.pos c; dsimp; omega) :
      j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) ▸ (lastPayloadEquiv N (K := K)).symm m
termination_by c - 1 - j.val

private lemma packPayload_last (m : Fin (mMsgC2 N) → K) (L : ∀ j : Fin c, MaskC2 N K j) :
    packPayload N m L ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ =
      (lastPayloadEquiv N (K := K)).symm m := by
  rw [packPayload]; have hnot : ¬ (c - 1 + 1 < c) := by have := NeZero.pos c; omega
  simp [hnot]
private lemma packPayload_lt (m : Fin (mMsgC2 N) → K) (L : ∀ j : Fin c, MaskC2 N K j)
    (j : Fin c) (hj : j.val + 1 < c) :
    packPayload N m L j = (splitPayload N ⟨j.val + 1, hj⟩ (Nat.succ_pos j.val)).symm
      (packPayload N m L ⟨j.val + 1, hj⟩, L ⟨j.val + 1, hj⟩) := by
  conv_lhs => rw [packPayload]
  simp only [hj, ↓reduceDIte]
private lemma splitPayload_packPayload (m : Fin (mMsgC2 N) → K) (L : ∀ j : Fin c, MaskC2 N K j)
    (j : Fin c) (hj : 0 < j.val) :
    splitPayload N j hj (packPayload N m L ⟨j.val - 1, by omega⟩) = (packPayload N m L j, L j) := by
  rcases j with ⟨_ | k, hk⟩
  · exact absurd hj (Nat.not_lt_zero 0)
  · conv_lhs => rw [packPayload]
    simp only [Nat.add_sub_cancel, hk, ↓reduceDIte]
    exact (splitPayload N ⟨k + 1, hk⟩ (Nat.succ_pos k)).apply_symm_apply _
private def layerEncK (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (P : PayloadC2 N K j) (L : MaskC2 N K j) (e : Fin (N.k j)) (b : Fin (tMaxC2 N)) : K :=
  if hb : b.val < tBlockC2 N j then
    unicastLayerLinearEncode (hkr j) (α j) (P ⟨b.val, hb⟩) (L ⟨b.val, hb⟩) e
  else 0
private def layerDecK (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (y : Fin (N.k j) → Fin (tMaxC2 N) → K) : PayloadC2 N K j :=
  fun b ↦ unicastLayerLinearDecode (hkr j) (α j)
    (fun e ↦ y e ⟨b.val, lt_of_lt_of_le b.isLt (tBlockC2_le_tMaxC2 N j)⟩)
private def relayEncK (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c) (hj : 0 < j.val)
    (yPrev : Fin (N.k ⟨j.val - 1, by omega⟩) → Fin (tMaxC2 N) → K) :
    Fin (N.k j) → Fin (tMaxC2 N) → K :=
  let p := splitPayload N j hj (layerDecK N α hkr ⟨j.val - 1, by omega⟩ yPrev)
  layerEncK N α hkr j p.1 p.2
private lemma layerEncK_add (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (P₁ P₂ : PayloadC2 N K j) (L₁ L₂ : MaskC2 N K j) :
    layerEncK N α hkr j (P₁ + P₂) (L₁ + L₂) =
      layerEncK N α hkr j P₁ L₁ + layerEncK N α hkr j P₂ L₂ := by
  ext e b; dsimp only [layerEncK, Pi.add_apply]; split_ifs
  · exact congrFun (unicastLayerLinearEncode_add (hkr j) (α j) _ _ _ _) e
  · simp
private lemma layerDecK_add (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (y₁ y₂ : Fin (N.k j) → Fin (tMaxC2 N) → K) :
    layerDecK N α hkr j (y₁ + y₂) = layerDecK N α hkr j y₁ + layerDecK N α hkr j y₂ := by
  ext b l; exact congrFun (unicastLayerLinearDecode_add (hkr j) (α j) _ _) l
private lemma layerDecK_layerEncK (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) (j : Fin c)
    (P : PayloadC2 N K j) (L : MaskC2 N K j) :
    layerDecK N α hkr j (layerEncK N α hkr j P L) = P := by
  ext b l; dsimp only [layerDecK, layerEncK]; simp only [b.isLt, ↓reduceDIte]
  exact congrFun (unicastLayerLinearDecode_encode (hkr j) (hα j) (P b) (L b)) l
private lemma relayEncK_add (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c) (hj : 0 < j.val)
    (y₁ y₂ : Fin (N.k ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) → Fin (tMaxC2 N) → K) :
    relayEncK N α hkr j hj (y₁ + y₂) = relayEncK N α hkr j hj y₁ + relayEncK N α hkr j hj y₂ := by
  dsimp only [relayEncK]; rw [layerDecK_add, map_add, Prod.fst_add, Prod.snd_add, layerEncK_add]
private lemma relayEncK_layerEncK_packPayload (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) (m : Fin (mMsgC2 N) → K)
    (L : ∀ j : Fin c, MaskC2 N K j) (j : Fin c) (hj : 0 < j.val) :
    relayEncK N α hkr j hj (layerEncK N α hkr ⟨j.val - 1, by omega⟩
      (packPayload N m L ⟨j.val - 1, by omega⟩) (L ⟨j.val - 1, by omega⟩)) =
      layerEncK N α hkr j (packPayload N m L j) (L j) := by
  dsimp only [relayEncK]; rw [layerDecK_layerEncK N α hkr hα, splitPayload_packPayload]

private def eBlockC2 : (Fin (tMaxC2 N) → K) ≃ (Fin (tMaxC2 N * dExt) → A) :=
  ((Equiv.piCongrRight fun _ ↦ eK).trans (Equiv.curry (Fin (tMaxC2 N)) (Fin dExt) A).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl A))

private def nodeRandC2 (K : Type) (j : Fin c) : Type :=
  match j.val with | 0 => ∀ i : Fin c, MaskC2 N K i | _ + 1 => PUnit
private instance instFintypeNodeRandC2 [Fintype K] (j : Fin c) : Fintype (nodeRandC2 N K j) := by
  rcases j with ⟨_ | k, hk⟩ <;> dsimp [nodeRandC2] <;> infer_instance
private instance instNonemptyNodeRandC2 (j : Fin c) : Nonempty (nodeRandC2 N K j) := by
  rcases j with ⟨_ | k, hk⟩ <;> dsimp [nodeRandC2] <;> infer_instance
private def mkRandC2 (L : ∀ i : Fin c, MaskC2 N K i) : ∀ j : Fin c, nodeRandC2 N K j
  | ⟨0, _⟩ => L | ⟨_ + 1, _⟩ => PUnit.unit

private abbrev codeC2 [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j) :
    UnicastRelayCode N A (tMaxC2 N * dExt) where
  Msg := Fin (mMsgC2 N) → K; fintypeMsg := inferInstance; nonemptyMsg := inferInstance
  NodeRand := nodeRandC2 N K; fintypeNodeRand := fun j ↦ instFintypeNodeRandC2 N j
  nonemptyNodeRand := fun j ↦ instNonemptyNodeRandC2 N j
  msgPMF := PMF.uniformFintype (Fin (mMsgC2 N) → K)
  randPMF := fun j ↦ PMF.uniformFintype (nodeRandC2 N K j)
  srcEnc := fun m L₀ e ↦ eBlockC2 N eK (layerEncK N α hkr 0 (packPayload N m L₀ 0) (L₀ 0) e)
  relayEnc := fun j hj yPrev _ e ↦
    eBlockC2 N eK (relayEncK N α hkr j hj (fun e' ↦ (eBlockC2 N eK).symm (yPrev e')) e)
  dec := fun yLast ↦ lastPayloadEquiv N (layerDecK N α hkr
    ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ (fun e' ↦ (eBlockC2 N eK).symm (yLast e')))

private lemma codeC2_noIntermediateRand [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j) :
    (codeC2 N eK α hkr).NoIntermediateRand := by
  rw [UnicastRelayCode.noIntermediateRand_iff]; rintro ⟨_ | k, hk⟩ hj
  · exact absurd hj (Nat.not_lt_zero 0)
  · change Subsingleton PUnit; infer_instance

private lemma codeC2_isCorrect [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j)) : (codeC2 N eK α hkr).IsCorrect := by
  rw [UnicastRelayCode.isCorrect_iff]; intro ⟨m, r⟩ _
  let L₀ : ∀ i : Fin c, MaskC2 N K i := r 0
  have hsig : ∀ (k : ℕ) (hk : k < c), (codeC2 N eK α hkr).layerSignal m r ⟨k, hk⟩ =
      fun e ↦ eBlockC2 N eK (layerEncK N α hkr ⟨k, hk⟩ (packPayload N m L₀ ⟨k, hk⟩)
        (L₀ ⟨k, hk⟩) e) := by
    intro k; induction k with
    | zero => intro hk; rw [show (⟨0, hk⟩ : Fin c) = 0 from rfl, UnicastRelayCode.layerSignal_zero]
    | succ k ih =>
        intro hk; rw [UnicastRelayCode.layerSignal_succ, ih (Nat.lt_of_succ_lt hk)]; ext e t
        simp_rw [Equiv.symm_apply_apply]
        change eBlockC2 N eK (relayEncK N α hkr ⟨k + 1, hk⟩ (Nat.succ_pos k)
          (layerEncK N α hkr ⟨k, Nat.lt_of_succ_lt hk⟩ _ _) e) t = _
        have hstep : relayEncK N α hkr ⟨k + 1, hk⟩ (Nat.succ_pos k)
            (layerEncK N α hkr ⟨k, Nat.lt_of_succ_lt hk⟩
              (packPayload N m L₀ ⟨k, Nat.lt_of_succ_lt hk⟩) (L₀ ⟨k, Nat.lt_of_succ_lt hk⟩)) =
            layerEncK N α hkr ⟨k + 1, hk⟩ (packPayload N m L₀ ⟨k + 1, hk⟩) (L₀ ⟨k + 1, hk⟩) :=
          relayEncK_layerEncK_packPayload N α hkr hα m L₀ ⟨k + 1, hk⟩ (Nat.succ_pos k)
        rw [hstep]
  change lastPayloadEquiv N (layerDecK N α hkr ⟨c - 1, _⟩
    (fun e' ↦ (eBlockC2 N eK).symm ((codeC2 N eK α hkr).layerSignal m r ⟨c - 1, _⟩ e'))) = m
  rw [hsig (c - 1) (Nat.sub_lt (NeZero.pos c) Nat.one_pos)]; simp_rw [Equiv.symm_apply_apply]
  change lastPayloadEquiv N (layerDecK N α hkr _ (layerEncK N α hkr _ _ _)) = m
  rw [layerDecK_layerEncK N α hkr hα, packPayload_last, LinearEquiv.apply_symm_apply]

private def impPairC2 (hkr : ∀ j : Fin c, N.r j < N.k j)
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt))
    (z : ∀ j : Fin c, Fin (N.r j) → Fin (tMaxC2 N * dExt) → A) (j : Fin c) :
    (Fin (N.k j) → Fin (tMaxC2 N) → K) × (Fin (N.k j) → Fin (tMaxC2 N) → K) :=
  let raw : Fin (N.k j) → Fin (tMaxC2 N) → K :=
    if hj : 0 < j.val then relayEncK N α hkr j hj (impPairC2 hkr atk z ⟨j.val - 1, by omega⟩).2
    else 0
  let prevObs : (i : Fin c) → i < j → (Fin (N.r i) → Fin (tMaxC2 N * dExt) → A) := fun i _ ↦ z i
  let s := atk.select j prevObs
  let delta : Fin (N.k j) → Fin (tMaxC2 N) → K := fun e b ↦
    if h : ∃ u, s u = e then
      (eBlockC2 N eK).symm (atk.modify j prevObs (z j) h.choose) b -
        (eBlockC2 N eK).symm (z j h.choose) b
    else 0
  (raw, raw + delta)
termination_by j.val

private lemma impPairC2_congr (hkr : ∀ j : Fin c, N.r j < N.k j)
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt))
    (z₁ z₂ : ∀ j : Fin c, Fin (N.r j) → Fin (tMaxC2 N * dExt) → A) :
    ∀ (k : ℕ) (j : Fin c) (_ : j.val < k),
      ((∀ i : Fin c, i < j → z₁ i = z₂ i) →
        (impPairC2 N eK α hkr atk z₁ j).1 = (impPairC2 N eK α hkr atk z₂ j).1) ∧
      ((∀ i : Fin c, i ≤ j → z₁ i = z₂ i) →
        (impPairC2 N eK α hkr atk z₁ j).2 = (impPairC2 N eK α hkr atk z₂ j).2) := by
  intro k; induction k with
  | zero => intro j hj; omega
  | succ k ih =>
      intro j hj
      have hraw : (∀ i : Fin c, i < j → z₁ i = z₂ i) →
          (impPairC2 N eK α hkr atk z₁ j).1 = (impPairC2 N eK α hkr atk z₂ j).1 := by
        intro hlt; rw [impPairC2, impPairC2]; dsimp only; split_ifs with hpos
        · congr 1; exact (ih ⟨j.val - 1, by omega⟩ (by dsimp; omega)).2
            fun i hi ↦ hlt i (by change i.val < j.val; change i.val ≤ j.val - 1 at hi; omega)
        · rfl
      refine ⟨hraw, fun hle ↦ ?_⟩
      have hrawEq := hraw fun i hi ↦ hle i hi.le
      have hprev : (fun (i : Fin c) (_ : i < j) ↦ z₁ i) = fun i _ ↦ z₂ i :=
        funext fun i ↦ funext fun hi ↦ hle i hi.le
      rw [impPairC2, impPairC2] at hrawEq ⊢; dsimp only at hrawEq ⊢
      rw [hrawEq, hprev, hle j le_rfl]

private lemma codeC2_attack_linear [Fintype K] (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j))
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt))
    (m : Fin (mMsgC2 N) → K) (r : ∀ j : Fin c, nodeRandC2 N K j) :
    ∀ (k : ℕ) (hk : k < c),
      let j : Fin c := ⟨k, hk⟩
      let obs := (codeC2 N eK α hkr).attackObs atk m r
      let L₀ : ∀ i : Fin c, MaskC2 N K i := r 0
      (∀ u : Fin (N.r j), (eBlockC2 N eK).symm (obs j u) =
        layerEncK N α hkr j (packPayload N m L₀ j) (L₀ j) (atk.select j (fun i _ ↦ obs i) u) +
          (impPairC2 N eK α hkr atk obs j).1 (atk.select j (fun i _ ↦ obs i) u)) ∧
      (fun e ↦ (eBlockC2 N eK).symm ((codeC2 N eK α hkr).attackDelivered atk m r j e)) =
        layerEncK N α hkr j (packPayload N m L₀ j) (L₀ j) +
          (impPairC2 N eK α hkr atk obs j).2 := by
  intro k; induction k with
  | zero =>
      intro hk; set obs := (codeC2 N eK α hkr).attackObs atk m r
      set L₀ : ∀ i : Fin c, MaskC2 N K i := r 0
      have h0 : (⟨0, hk⟩ : Fin c) = 0 := rfl; rw [h0]
      have himp0 : (impPairC2 N eK α hkr atk obs 0).1 = 0 := by rw [impPairC2]; simp
      have hobs0 : ∀ u : Fin (N.r 0), (eBlockC2 N eK).symm (obs 0 u) =
          layerEncK N α hkr 0 (packPayload N m L₀ 0) (L₀ 0) (atk.select 0 (fun i _ ↦ obs i) u) +
            (impPairC2 N eK α hkr atk obs 0).1 (atk.select 0 (fun i _ ↦ obs i) u) := fun u ↦ by
        rw [himp0, Pi.zero_apply, add_zero,
          show obs 0 = (codeC2 N eK α hkr).attackObs atk m r 0 from rfl,
          (codeC2 N eK α hkr).attackObs_zero]; exact (eBlockC2 N eK).symm_apply_apply _
      refine ⟨hobs0, ?_⟩; ext e b
      rw [(codeC2 N eK α hkr).attackDelivered_zero]; conv_rhs => rw [impPairC2]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Pi.add_apply, zero_add]
      split_ifs with h
      · have hcu := congrFun (hobs0 h.choose) b
        rw [himp0, Pi.zero_apply, add_zero, h.choose_spec] at hcu; rw [hcu]; ring
      · rw [Equiv.symm_apply_apply, add_zero]
  | succ k ih =>
      intro hk; set j : Fin c := ⟨k + 1, hk⟩
      set obs := (codeC2 N eK α hkr).attackObs atk m r; set L₀ : ∀ i : Fin c, MaskC2 N K i := r 0
      obtain ⟨_, ihD⟩ := ih (Nat.lt_of_succ_lt hk)
      have hrawEq : (fun e ↦ (eBlockC2 N eK).symm ((codeC2 N eK α hkr).relayEnc j (Nat.succ_pos k)
          ((codeC2 N eK α hkr).attackDelivered atk m r ⟨k, Nat.lt_of_succ_lt hk⟩) (r j) e)) =
          layerEncK N α hkr j (packPayload N m L₀ j) (L₀ j) +
            (impPairC2 N eK α hkr atk obs j).1 := by
        ext e b
        change (eBlockC2 N eK).symm (eBlockC2 N eK (relayEncK N α hkr j (Nat.succ_pos k)
          (fun e' ↦ (eBlockC2 N eK).symm ((codeC2 N eK α hkr).attackDelivered atk m r
            ⟨k, Nat.lt_of_succ_lt hk⟩ e')) e)) b = _
        have ihD' : (fun e' : Fin (N.k ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) ↦
            (eBlockC2 N eK).symm ((codeC2 N eK α hkr).attackDelivered atk m r
              ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ e')) =
            layerEncK N α hkr ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
              (packPayload N m L₀ ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
              (L₀ ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) +
            (impPairC2 N eK α hkr atk obs
              ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).2 := ihD
        rw [Equiv.symm_apply_apply]
        change relayEncK N α hkr j (Nat.succ_pos k)
          (fun e' : Fin (N.k ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) ↦
            (eBlockC2 N eK).symm ((codeC2 N eK α hkr).attackDelivered atk m r
              ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ e')) e b = _
        rw [ihD', relayEncK_add,
          relayEncK_layerEncK_packPayload N α hkr hα m L₀ j (Nat.succ_pos k)]
        conv_rhs => rw [impPairC2]
        simp only [j, Nat.succ_pos, ↓reduceDIte, Pi.add_apply]
      have hobsj : ∀ u : Fin (N.r j), (eBlockC2 N eK).symm (obs j u) =
          layerEncK N α hkr j (packPayload N m L₀ j) (L₀ j) (atk.select j (fun i _ ↦ obs i) u) +
            (impPairC2 N eK α hkr atk obs j).1 (atk.select j (fun i _ ↦ obs i) u) := fun u ↦ by
        rw [show obs j = (codeC2 N eK α hkr).attackObs atk m r j from rfl,
          (codeC2 N eK α hkr).attackObs_succ atk m r hk]
        exact congrFun hrawEq (atk.select j (fun i _ ↦ obs i) u)
      refine ⟨hobsj, ?_⟩; ext e b
      rw [(codeC2 N eK α hkr).attackDelivered_succ atk m r hk e]
      have himp2 : (impPairC2 N eK α hkr atk obs j).2 e b = (impPairC2 N eK α hkr atk obs j).1 e b +
          if h : ∃ u, atk.select j (fun i _ ↦ obs i) u = e then
            (eBlockC2 N eK).symm (atk.modify j (fun i _ ↦ obs i) (obs j) h.choose) b -
              (eBlockC2 N eK).symm (obs j h.choose) b
          else 0 := by
        conv_lhs => rw [impPairC2]
        conv_rhs => rw [impPairC2]
        rfl
      rw [Pi.add_apply, Pi.add_apply, himp2]; dsimp only; split_ifs with h
      · have hcu := congrFun (hobsj h.choose) b
        rw [h.choose_spec, Pi.add_apply] at hcu; rw [hcu]; ring
      · have heq := congrFun (congrFun hrawEq e) b
        rw [Pi.add_apply, Pi.add_apply] at heq; rw [heq, add_zero]

private def reconC2 (hkr : ∀ j : Fin c, N.r j < N.k j)
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt))
    (w : ∀ j : Fin c, Fin (tBlockC2 N j) → Fin (N.r j) → K) (j : Fin c) :
    Fin (N.r j) → Fin (tMaxC2 N * dExt) → A :=
  let zPref : ∀ i : Fin c, Fin (N.r i) → Fin (tMaxC2 N * dExt) → A :=
    fun i ↦ if i < j then reconC2 hkr atk w i else fun _ ↦ eBlockC2 N eK 0
  let s := atk.select j (fun i _ ↦ reconC2 hkr atk w i)
  fun u ↦ eBlockC2 N eK (fun b ↦
    (if hb : b.val < tBlockC2 N j then w j ⟨b.val, hb⟩ u else 0) +
      (impPairC2 N eK α hkr atk zPref j).1 (s u) b)
termination_by j.val

private lemma reconC2_apply (hkr : ∀ j : Fin c, N.r j < N.k j)
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt))
    (w : ∀ j : Fin c, Fin (tBlockC2 N j) → Fin (N.r j) → K)
    (j : Fin c) (u : Fin (N.r j)) (b : Fin (tMaxC2 N)) :
    (eBlockC2 N eK).symm (reconC2 N eK α hkr atk w j u) b =
      (if hb : b.val < tBlockC2 N j then w j ⟨b.val, hb⟩ u else 0) +
        (impPairC2 N eK α hkr atk (reconC2 N eK α hkr atk w) j).1
          (atk.select j (fun i _ ↦ reconC2 N eK α hkr atk w i) u) b := by
  conv_lhs => rw [reconC2]
  rw [Equiv.symm_apply_apply]; congr 1
  exact congrFun (congrFun ((impPairC2_congr N eK α hkr atk
    (fun i ↦ if i < j then reconC2 N eK α hkr atk w i else fun _ ↦ eBlockC2 N eK 0)
    (reconC2 N eK α hkr atk w) c j j.isLt).1 (fun i hi ↦ by simp [hi])) _) b

private def invMaskC2Aux (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j))
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt)) (m : Fin (mMsgC2 N) → K)
    (w : ∀ j : Fin c, Fin (tBlockC2 N j) → Fin (N.r j) → K) (j : Fin c) :
    PayloadC2 N K j × MaskC2 N K j :=
  let P : PayloadC2 N K j :=
    if hj : j.val + 1 < c then
      (splitPayload N ⟨j.val + 1, hj⟩ (Nat.succ_pos j.val)).symm
        (invMaskC2Aux hkr hα atk m w ⟨j.val + 1, hj⟩)
    else
      (Fin.ext (by have := j.isLt; have := NeZero.pos c; dsimp; omega) :
        j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) ▸ (lastPayloadEquiv N (K := K)).symm m
  let z := reconC2 N eK α hkr atk w
  (P, fun b ↦ (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
    (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ z i)) (P b))).symm (w j b))
termination_by c - 1 - j.val

private lemma invMaskC2Aux_snd (hkr : ∀ j : Fin c, N.r j < N.k j)
    (hα : ∀ j : Fin c, Function.Injective (α j))
    (atk : UnicastAdaptiveActiveAttack N A (tMaxC2 N * dExt)) (m : Fin (mMsgC2 N) → K)
    (w : ∀ j : Fin c, Fin (tBlockC2 N j) → Fin (N.r j) → K) (j : Fin c) (b : Fin (tBlockC2 N j)) :
    (invMaskC2Aux N eK α hkr hα atk m w j).2 b =
      (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
        (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ reconC2 N eK α hkr atk w i))
        ((invMaskC2Aux N eK α hkr hα atk m w j).1 b))).symm (w j b) := by
  have h1 : (invMaskC2Aux N eK α hkr hα atk m w j).1 =
      if hj : j.val + 1 < c then
        (splitPayload N ⟨j.val + 1, hj⟩ (Nat.succ_pos j.val)).symm
          (invMaskC2Aux N eK α hkr hα atk m w ⟨j.val + 1, hj⟩)
      else
        (Fin.ext (by have := j.isLt; have := NeZero.pos c; dsimp; omega) :
          j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩) ▸
          (lastPayloadEquiv N (K := K)).symm m := by
    conv_lhs => rw [invMaskC2Aux]
  set bijR := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
    (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ reconC2 N eK α hkr atk w i))
    ((invMaskC2Aux N eK α hkr hα atk m w j).1 b))
  apply bijR.injective; rw [Equiv.apply_symm_apply]
  conv_lhs => rw [invMaskC2Aux]
  dsimp only [bijR]; rw [h1]
  exact (Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
    (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ reconC2 N eK α hkr atk w i)) _)).apply_symm_apply
    (w j b)

private lemma codeC2_isAdaptiveActiveSecret [Fintype K] [Fintype A]
    (hkr : ∀ j : Fin c, N.r j < N.k j) (hα : ∀ j : Fin c, Function.Injective (α j)) :
    (codeC2 N eK α hkr).IsAdaptiveActiveSecret := by
  rw [UnicastRelayCode.isAdaptiveActiveSecret_iff]; dsimp only; intro atk
  let _ : MeasurableSpace (codeC2 N eK α hkr).SampleSpace := ⊤
  let _ : MeasurableSpace (codeC2 N eK α hkr).Msg := ⊤; let _ : MeasurableSpace A := ⊤
  let Obs := ∀ j : Fin c, Fin (N.r j) → Fin (tMaxC2 N * dExt) → A
  let Act := ∀ j : Fin c, Fin (tBlockC2 N j) → Fin (N.r j) → K
  let _ : MeasurableSpace Act := ⊤
  let extract : Obs → Act := fun z j b u ↦
    let b' : Fin (tMaxC2 N) := ⟨b.val, lt_of_lt_of_le b.isLt (tBlockC2_le_tMaxC2 N j)⟩
    (eBlockC2 N eK).symm (z j u) b' -
      (impPairC2 N eK α hkr atk z j).1 (atk.select j (fun i _ ↦ z i) u) b'
  let recon : Act → Obs := reconC2 N eK α hkr atk
  let obsRV : (codeC2 N eK α hkr).SampleSpace → Obs :=
    fun ω j ↦ (codeC2 N eK α hkr).attackObs atk ω.1 ω.2 j
  let actRV : (codeC2 N eK α hkr).SampleSpace → Act := fun ω ↦ extract (obsRV ω)
  have hExtRec : ∀ w : Act, extract (recon w) = w := fun w ↦ by
    funext j b u; dsimp only [extract, recon]
    rw [reconC2_apply]; simp only [b.isLt, ↓reduceDIte, add_sub_cancel_right]
  have hRecExt : ∀ ω : (codeC2 N eK α hkr).SampleSpace, recon (actRV ω) = obsRV ω := by
    intro ⟨m, r⟩; set obs := obsRV (m, r)
    suffices h : ∀ (k : ℕ) (j : Fin c), j.val < k → recon (extract obs) j = obs j from
      funext fun j ↦ h c j j.isLt
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
        intro j hj
        have hlt : ∀ i : Fin c, i < j → recon (extract obs) i = obs i :=
          fun i hi ↦ ih i (by change i.val < j.val at hi; omega)
        have hprev : (fun (i : Fin c) (_ : i < j) ↦ recon (extract obs) i) = fun i _ ↦ obs i :=
          funext fun i ↦ funext fun hi ↦ hlt i hi
        have himp := (impPairC2_congr N eK α hkr atk _ _ c j j.isLt).1 hlt
        funext u; apply (eBlockC2 N eK).symm.injective; funext b
        rw [reconC2_apply, hprev, himp]
        have hlin := congrFun ((codeC2_attack_linear N eK α hkr hα atk m r j.val j.isLt).1 u) b
        rw [Pi.add_apply] at hlin; split_ifs with hb
        · dsimp only [extract]; rw [sub_add_cancel]
        · rw [zero_add, hlin, layerEncK, dite_eq_right_iff.mpr fun h ↦ absurd h hb, zero_add]
  have hInvPack : ∀ (m : Fin (mMsgC2 N) → K) (w : Act) (d : ℕ) (j : Fin c), c - 1 - j.val = d →
      (invMaskC2Aux N eK α hkr hα atk m w j).1 =
        packPayload N m (fun i ↦ (invMaskC2Aux N eK α hkr hα atk m w i).2) j := by
    intro m w d; induction d with
    | zero =>
        intro j hj
        have hjL : j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ :=
          Fin.ext (by have := j.isLt; dsimp; omega)
        subst hjL; rw [packPayload_last, invMaskC2Aux]
        have hnot : ¬ (c - 1 + 1 < c) := by have := NeZero.pos c; omega
        simp [hnot]
    | succ d ih =>
        intro j hj; have hlt : j.val + 1 < c := by omega
        conv_lhs => rw [invMaskC2Aux]
        rw [packPayload_lt N m _ j hlt]
        simp only [hlt, ↓reduceDIte]
        exact congrArg _ (Prod.ext (ih ⟨j.val + 1, hlt⟩ (by dsimp; omega)) rfl)
  have hmaskEq : ∀ (m : Fin (mMsgC2 N) → K) (r : ∀ j, nodeRandC2 N K j) (j : Fin c),
      (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) j).1 = packPayload N m (r 0) j →
      (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) j).2 = r 0 j := by
    intro m r j hP; funext b
    set w := actRV (m, r); set Pj := (invMaskC2Aux N eK α hkr hα atk m w j).1
    rw [invMaskC2Aux_snd]
    set bij := Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective (hkr j) (hα j)
      (atk.select_inj j (fun i _ ↦ recon w i)) (Pj b))
    apply bij.injective; rw [Equiv.apply_symm_apply]; funext u
    have hlin := congrFun ((codeC2_attack_linear N eK α hkr hα atk m r j.val j.isLt).1 u)
      ⟨b.val, lt_of_lt_of_le b.isLt (tBlockC2_le_tMaxC2 N j)⟩
    rw [Pi.add_apply] at hlin; dsimp only [w, actRV, extract, bij]
    rw [hRecExt (m, r), hlin, add_sub_cancel_right, layerEncK]
    simp only [b.isLt, ↓reduceDIte, show Pj = packPayload N m (r 0) j from hP, Fin.eta]
    rfl
  have hleft : ∀ (m : Fin (mMsgC2 N) → K) (r : ∀ j, nodeRandC2 N K j) (d : ℕ) (j : Fin c),
      c - 1 - j.val = d →
      (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) j).1 = packPayload N m (r 0) j ∧
      (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) j).2 = r 0 j := by
    intro m r d; induction d with
    | zero =>
        intro j hj
        let jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
        have hjL : j = jL := Fin.ext (by have := j.isLt; dsimp [jL]; omega)
        subst hjL; have hnot : ¬ (c - 1 + 1 < c) := by have := NeZero.pos c; omega
        have hP : (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) jL).1 =
            packPayload N m (r 0) jL := by
          dsimp only [jL]; rw [packPayload_last N m (r 0)]; conv_lhs => rw [invMaskC2Aux]
          simp [hnot]
        exact ⟨hP, hmaskEq m r jL hP⟩
    | succ d ih =>
        intro j hj; have hlt : j.val + 1 < c := by omega
        obtain ⟨ihP, ihL⟩ := ih ⟨j.val + 1, hlt⟩ (by dsimp; omega)
        have hP : (invMaskC2Aux N eK α hkr hα atk m (actRV (m, r)) j).1 =
            packPayload N m (r 0) j := by
          conv_lhs => rw [invMaskC2Aux]
          rw [packPayload_lt N m (r 0) j hlt]
          simp only [hlt, ↓reduceDIte]
          exact congrArg _ (Prod.ext ihP ihL)
        exact ⟨hP, hmaskEq m r j hP⟩
  have hright : ∀ (m : Fin (mMsgC2 N) → K) (w : Act),
      obsRV (m, mkRandC2 N (fun i ↦ (invMaskC2Aux N eK α hkr hα atk m w i).2)) = recon w := by
    intro m w; set L : ∀ i, MaskC2 N K i := fun i ↦ (invMaskC2Aux N eK α hkr hα atk m w i).2
    set r : ∀ j, nodeRandC2 N K j := mkRandC2 N L
    suffices h : ∀ (k : ℕ) (j : Fin c), j.val < k → obsRV (m, r) j = recon w j from
      funext fun j ↦ h c j j.isLt
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
        intro j hj
        have hlt : ∀ i : Fin c, i < j → obsRV (m, r) i = recon w i :=
          fun i hi ↦ ih i (by change i.val < j.val at hi; omega)
        have hprev : (fun (i : Fin c) (_ : i < j) ↦ obsRV (m, r) i) = fun i _ ↦ recon w i :=
          funext fun i ↦ funext fun hi ↦ hlt i hi
        have himp := (impPairC2_congr N eK α hkr atk _ _ c j j.isLt).1 hlt
        funext u; apply (eBlockC2 N eK).symm.injective; funext b
        have hlin := congrFun ((codeC2_attack_linear N eK α hkr hα atk m r j.val j.isLt).1 u) b
        simp only [Fin.eta, Pi.add_apply] at hlin
        rw [hlin, reconC2_apply, hprev, himp]; congr 1
        dsimp only [layerEncK]; split_ifs with hb
        · rw [show r 0 = L from rfl, ← hInvPack m w (c - 1 - j.val) j rfl]
          have hL := invMaskC2Aux_snd N eK α hkr hα atk m w j ⟨b.val, hb⟩
          change unicastLayerLinearEncode (hkr j) (α j) _ (L j ⟨b.val, hb⟩) _ = _
          dsimp only [L]; rw [hL]
          exact congrFun ((Equiv.ofBijective _ (unicastLayerLinearEncode_wiretap_bijective
            (hkr j) (hα j) (atk.select_inj j (fun i _ ↦ recon w i))
            ((invMaskC2Aux N eK α hkr hα atk m w j).1 ⟨b.val, hb⟩))).apply_symm_apply
            (w j ⟨b.val, hb⟩)) u
        · rfl
  let e : (codeC2 N eK α hkr).SampleSpace ≃ (codeC2 N eK α hkr).Msg × Act :=
    { toFun := fun ω ↦ (ω.1, actRV ω)
      invFun := fun p ↦ (p.1, mkRandC2 N (fun i ↦ (invMaskC2Aux N eK α hkr hα atk p.1 p.2 i).2))
      left_inv := fun ⟨m, r⟩ ↦ Prod.ext rfl (funext fun ⟨k, hk⟩ ↦ by
        rcases k with _ | k
        · exact funext fun i ↦ (hleft m r (c - 1 - i.val) i rfl).2
        · have _ := (UnicastRelayCode.noIntermediateRand_iff _).mp
            (codeC2_noIntermediateRand N eK α hkr) ⟨k + 1, hk⟩ (Nat.succ_pos k)
          exact Subsingleton.elim _ _)
      right_inv := fun ⟨m, w⟩ ↦ Prod.ext rfl (by
        change extract (obsRV (m, mkRandC2 N _)) = w; rw [hright m w, hExtRec w]) }
  exact condEntropyRVReal_eq_of_uniform_equiv (codeC2 N eK α hkr) rfl (fun _ ↦ rfl)
    obsRV actRV extract recon (fun _ ↦ rfl) hRecExt e (fun _ ↦ rfl)

private lemma codeC2_rate [Fintype K] [Fintype A] (hcardA : Fintype.card A = N.q) (hdExt : 0 < dExt)
    (hkr : ∀ j : Fin c, N.r j < N.k j) : (codeC2 N eK α hkr).rate = N.capacityFormula2 := by
  have hcardK : Fintype.card K = N.q ^ dExt := by
    rw [Fintype.card_congr eK, Fintype.card_fun, Fintype.card_fin, hcardA]
  rw [rate_of_uniform (codeC2 N eK α hkr) rfl (fun _ ↦ rfl), ← mMsgC2_div_tMaxC2 N hkr]
  change (Real.log (Fintype.card (Fin (mMsgC2 N) → K) : ℝ) / Real.log 2) /
      ((tMaxC2 N * dExt : ℕ) : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, hcardK, ← pow_mul, Nat.cast_pow, Real.log_pow,
    Nat.cast_mul, Nat.cast_mul]
  have hd_ne : (dExt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdExt.ne'
  have ht_ne : (tMaxC2 N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tMaxC2_pos N hkr).ne'
  field_simp [hd_ne, ht_ne]

end AchievabilityC2

/-- **Operational Achievability of $C_2$ (zero intermediate randomness)**: over any prime-power
alphabet `A` of cardinality $q = p^a$, there exists a zero-error, adaptive+active secret $n$-shot
operational code ($n > 0$) without intermediate randomness attaining rate `N.capacityFormula2`. -/
theorem exists_code_achieving_capacityFormula2 {c p a : ℕ} [NeZero c] [Fact p.Prime]
    (N : UnicastRelayNetwork c) (ha : 0 < a) (hq : N.q = p ^ a)
    (A : Type) [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ (n : ℕ) (_ : 0 < n) (C : UnicastRelayCode N A n),
      C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧
        C.rate = N.capacityFormula2 := by
  have _ : Nonempty A := Fintype.card_pos_iff.mp (by rw [hcardA]; have := N.hq; omega)
  by_cases hkr : ∀ j : Fin c, N.r j < N.k j
  · obtain ⟨dExt, hdExt, K, _, _, eK, α, hα⟩ := exists_extField_data N ha hq A hcardA
    exact ⟨tMaxC2 N * dExt, Nat.mul_pos (tMaxC2_pos N hkr) hdExt, codeC2 N eK α hkr,
      codeC2_noIntermediateRand N eK α hkr, codeC2_isCorrect N eK α hkr hα,
      codeC2_isAdaptiveActiveSecret N eK α hkr hα, codeC2_rate N eK α hcardA hdExt hkr⟩
  · push Not at hkr; obtain ⟨j₀, hj₀⟩ := hkr
    rw [capacityFormula2_eq_zero_of_exists_eq N (le_antisymm (N.r_le_k j₀) hj₀)]
    exact exists_zero_rate_code N A

/-! ### 4. Linear unicast relay codes and non-vacuity witness -/

namespace UnicastRelayCode

/-- A unicast relay code `C` over a field `A` is an `A`-linear code if its message space `C.Msg`
and node randomness spaces `C.NodeRand j` carry `A`-vector space structures with respect to which
the source encoder `srcEnc`, every intermediate relay encoder `relayEnc`, and the terminal decoder
`dec` are `A`-linear maps in their vector arguments. -/
def IsLinearCode {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {n : ℕ}
    (A : Type) [Field A] (C : UnicastRelayCode N A n) : Prop :=
  ∃ (_ : AddCommGroup C.Msg) (_ : Module A C.Msg)
    (_ : ∀ j : Fin c, AddCommGroup (C.NodeRand j))
    (_ : ∀ j : Fin c, Module A (C.NodeRand j)),
    (∀ m₁ m₂ l₁ l₂, C.srcEnc (m₁ + m₂) (l₁ + l₂) = C.srcEnc m₁ l₁ + C.srcEnc m₂ l₂) ∧
    (∀ (s : A) m l, C.srcEnc (s • m) (s • l) = s • C.srcEnc m l) ∧
    (∀ (j : Fin c) (hj : 0 < j.val) y₁ y₂ l₁ l₂,
      C.relayEnc j hj (y₁ + y₂) (l₁ + l₂) = C.relayEnc j hj y₁ l₁ + C.relayEnc j hj y₂ l₂) ∧
    (∀ (j : Fin c) (hj : 0 < j.val) (s : A) y l,
      C.relayEnc j hj (s • y) (s • l) = s • C.relayEnc j hj y l) ∧
    (∀ y₁ y₂, C.dec (y₁ + y₂) = C.dec y₁ + C.dec y₂) ∧
    (∀ (s : A) y, C.dec (s • y) = s • C.dec y)

/-- Definitional characterization of `UnicastRelayCode.IsLinearCode`. -/
lemma isLinearCode_iff {c : ℕ} [NeZero c] {N : UnicastRelayNetwork c} {n : ℕ}
    (A : Type) [Field A] (C : UnicastRelayCode N A n) :
    C.IsLinearCode A ↔
      ∃ (_ : AddCommGroup C.Msg) (_ : Module A C.Msg)
        (_ : ∀ j : Fin c, AddCommGroup (C.NodeRand j))
        (_ : ∀ j : Fin c, Module A (C.NodeRand j)),
        (∀ m₁ m₂ l₁ l₂, C.srcEnc (m₁ + m₂) (l₁ + l₂) = C.srcEnc m₁ l₁ + C.srcEnc m₂ l₂) ∧
        (∀ (s : A) m l, C.srcEnc (s • m) (s • l) = s • C.srcEnc m l) ∧
        (∀ (j : Fin c) (hj : 0 < j.val) y₁ y₂ l₁ l₂,
          C.relayEnc j hj (y₁ + y₂) (l₁ + l₂) = C.relayEnc j hj y₁ l₁ + C.relayEnc j hj y₂ l₂) ∧
        (∀ (j : Fin c) (hj : 0 < j.val) (s : A) y l,
          C.relayEnc j hj (s • y) (s • l) = s • C.relayEnc j hj y l) ∧
        (∀ y₁ y₂, C.dec (y₁ + y₂) = C.dec y₁ + C.dec y₂) ∧
        (∀ (s : A) y, C.dec (s • y) = s • C.dec y) := Iff.rfl

end UnicastRelayCode

section LinearAchievability

private lemma exists_extField_linear_data {c : ℕ} (N : UnicastRelayNetwork c) (A : Type)
    [Field A] [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ (dExt : ℕ) (_ : 0 < dExt) (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra A K)
      (_ : K ≃ₗ[A] (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K),
      ∀ j : Fin c, Function.Injective (α j) := by
  obtain ⟨p, hchar, a, hp, hcardAp⟩ := FiniteField.card' A
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hfrA : Module.finrank (ZMod p) A = a :=
    Nat.pow_right_injective hp.one_lt ((FiniteField.pow_finrank_eq_card p A).trans hcardAp)
  let dExt : ℕ := Finset.univ.sup N.k + 1
  have hdExt : 0 < dExt := Nat.succ_pos _
  have hpos : 0 < (a : ℕ) * dExt := Nat.mul_pos a.pos hdExt
  let K : Type := GaloisField p ((a : ℕ) * dExt); let _ : Fintype K := Fintype.ofFinite K
  have hfrK : Module.finrank (ZMod p) K = (a : ℕ) * dExt := GaloisField.finrank p hpos.ne'
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := A) (L := K)
    ⟨dExt, by rw [hfrA, hfrK]⟩
  let _ : Algebra A K := f.toRingHom.toAlgebra
  have hcardK : Fintype.card K = N.q ^ dExt := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p ((a : ℕ) * dExt) hpos.ne', pow_mul,
      ← hcardAp, hcardA]
  have hfrAK : Module.finrank A K = dExt := by
    have hpow := Module.card_eq_pow_finrank (K := A) (V := K); rw [hcardK, hcardA] at hpow
    exact Nat.pow_right_injective (by have := N.hq; omega) hpow.symm
  have _ : Module.Finite A K :=
    ⟨⟨Finset.univ, eq_top_iff.mpr fun x _ ↦ Submodule.subset_span (Finset.mem_univ x)⟩⟩
  let eK : K ≃ₗ[A] (Fin dExt → A) := (Module.finBasisOfFinrankEq A K hfrAK).equivFun
  have hexEmb : ∀ j : Fin c, ∃ αj : Fin (N.k j) → K, Function.Injective αj := fun j ↦ by
    have hkj : N.k j < dExt := Nat.lt_succ_of_le (Finset.le_sup (f := N.k) (Finset.mem_univ j))
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (N.k j)) (β := K) <| by
      rw [Fintype.card_fin, hcardK]
      exact (hkj.trans (Nat.lt_two_pow_self (n := dExt))).le.trans (Nat.pow_le_pow_left N.hq dExt)
    exact ⟨emb, emb.injective⟩
  obtain ⟨α, hα⟩ := Classical.axiomOfChoice hexEmb
  exact ⟨dExt, hdExt, K, inferInstance, inferInstance, inferInstance, eK, α, hα⟩

private lemma exists_zero_rate_linear_code {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    (A : Type) [Field A] [Fintype A] :
    ∃ n > 0, ∃ C : UnicastRelayCode N A n,
      C.IsLinearCode A ∧ C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧
        C.rate = 0 := by
  let C : UnicastRelayCode N A 1 :=
    ⟨PUnit, inferInstance, inferInstance, fun _ ↦ PUnit, fun _ ↦ inferInstance,
      fun _ ↦ inferInstance, PMF.pure PUnit.unit, fun _ ↦ PMF.pure PUnit.unit,
      fun _ _ _ _ ↦ 0, fun _ _ _ _ _ _ ↦ 0, fun _ ↦ PUnit.unit⟩
  have hconst : C.msgRV = fun _ : C.SampleSpace ↦ PUnit.unit := funext fun _ ↦ rfl
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg
  let _ : MeasurableSpace C.Msg := ⊤; let _ : MeasurableSpace A := ⊤
  have _ := C.isProbabilityMeasure_measure
  refine ⟨1, Nat.one_pos, C,
    ⟨inferInstance, inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun _ _ _ _ ↦ by ext _ _; simp [C], fun _ _ _ ↦ by ext _ _; simp [C],
      fun _ _ _ _ _ _ ↦ by ext _ _; simp [C], fun _ _ _ _ _ ↦ by ext _ _; simp [C],
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    (UnicastRelayCode.noIntermediateRand_iff C).mpr fun _ _ ↦ inferInstance,
    (UnicastRelayCode.isCorrect_iff C).mpr fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [UnicastRelayCode.isAdaptiveActiveSecret_iff]; dsimp only; intro _
    rw [hconst, condEntropyRVReal_const_left PUnit.unit Measurable.of_discrete.aemeasurable,
      shannonEntropyRVReal_const]
  · rw [UnicastRelayCode.rate_def]; dsimp only; rw [hconst, shannonEntropyRVReal_const]; norm_num
private lemma unicastLayerLinearEncode_smul {K : Type*} [Field K] {r k : ℕ} (hkr : r < k)
    (α : Fin k → K) (a : K) (msg : Fin (k - r) → K) (mask : Fin r → K) :
    unicastLayerLinearEncode hkr α (a • msg) (a • mask) =
      a • unicastLayerLinearEncode hkr α msg mask := by
  ext j; simp only [unicastLayerLinearEncode_def, unicastLayerMsgOffset_def, Pi.smul_apply,
    smul_eq_mul]; split_ifs <;> simp only [mul_add, Finset.mul_sum, mul_assoc, zero_add]
private lemma unicastLayerLinearDecode_smul {K : Type*} [Field K] {r k : ℕ} (hkr : r < k)
    (α : Fin k → K) (a : K) (y : Fin k → K) :
    unicastLayerLinearDecode hkr α (a • y) = a • unicastLayerLinearDecode hkr α y := by
  ext l; simp only [unicastLayerLinearDecode_def, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.mul_sum, mul_assoc]
private lemma alg_smul_fun {A K : Type*} [Field A] [Field K] [Algebra A K] {ι : Type*}
    (s : A) (f : ι → K) : s • f = (algebraMap A K s) • f :=
  funext fun i ↦ Algebra.smul_def s (f i)
private lemma padC1_add {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [AddCommGroup K]
    (j : Fin c) (u₁ u₂ : Fin (mC1 N) → K) : padC1 N j (u₁ + u₂) = padC1 N j u₁ + padC1 N j u₂ := by
  ext i; dsimp only [padC1, Pi.add_apply]; split_ifs <;> simp
private lemma padC1_smul {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (j : Fin c) (a : K) (u : Fin (mC1 N) → K) : padC1 N j (a • u) = a • padC1 N j u := by
  ext i; dsimp only [padC1, Pi.smul_apply]; split_ifs <;> simp
private lemma codeC1_isLinearCode {c dExt : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    {A K : Type} [Field A] [Field K] [Fintype K] [Algebra A K]
    (eK : K ≃ₗ[A] (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K)
    (hkr : ∀ j : Fin c, N.r j < N.k j) : (codeC1 N eK.toEquiv α hkr).IsLinearCode A := by
  have hSadd : ∀ {m} (y₁ y₂ : Fin m → Fin dExt → A), (fun e' ↦ eK.symm ((y₁ + y₂) e')) =
      (fun e' ↦ eK.symm (y₁ e')) + (fun e' ↦ eK.symm (y₂ e')) :=
    fun _ _ ↦ funext fun e' ↦ map_add eK.symm _ _
  have hSsmul : ∀ {m} (s : A) (y : Fin m → Fin dExt → A), (fun e' ↦ eK.symm ((s • y) e')) =
      (algebraMap A K s) • (fun e' ↦ eK.symm (y e')) := fun s y ↦ funext fun e' ↦ by
    change eK.symm (s • y e') = algebraMap A K s * eK.symm (y e')
    rw [map_smul, Algebra.smul_def]
  refine ⟨inferInstance, inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ l₁ l₂; ext e t
    change eK (unicastLayerLinearEncode (hkr 0) (α 0) (padC1 N 0 (m₁ + m₂)) (l₁ + l₂) e) t = _
    rw [padC1_add, unicastLayerLinearEncode_add, Pi.add_apply, map_add]; rfl
  · intro s m l; ext e t
    change eK (unicastLayerLinearEncode (hkr 0) (α 0) (padC1 N 0 (s • m)) (s • l) e) t = _
    rw [alg_smul_fun (A := A) s m, alg_smul_fun (A := A) s l, padC1_smul,
      unicastLayerLinearEncode_smul, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
  · intro j hj y₁ y₂ l₁ l₂; ext e t; let jP : Fin c := ⟨j.val - 1, by omega⟩
    change eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j (unpadC1 N jP
      (unicastLayerLinearDecode (hkr jP) (α jP) (fun e' ↦ eK.symm ((y₁ + y₂) e')))))
      (l₁ + l₂) e) t = _
    rw [hSadd, unicastLayerLinearDecode_add]
    change eK (unicastLayerLinearEncode (hkr j) (α j)
      (padC1 N j (unpadC1 N jP _ + unpadC1 N jP _)) (l₁ + l₂) e) t = _
    rw [padC1_add, unicastLayerLinearEncode_add, Pi.add_apply, map_add]; rfl
  · intro j hj s y l; ext e t; let jP : Fin c := ⟨j.val - 1, by omega⟩
    change eK (unicastLayerLinearEncode (hkr j) (α j) (padC1 N j (unpadC1 N jP
      (unicastLayerLinearDecode (hkr jP) (α jP) (fun e' ↦ eK.symm ((s • y) e')))))
      (s • l) e) t = _
    rw [hSsmul, unicastLayerLinearDecode_smul]
    change eK (unicastLayerLinearEncode (hkr j) (α j)
      (padC1 N j ((algebraMap A K s) • unpadC1 N jP _)) (s • l) e) t = _
    rw [padC1_smul, alg_smul_fun (A := A) s l, unicastLayerLinearEncode_smul, Pi.smul_apply,
      smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
  · intro y₁ y₂; ext i; let jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
    change unpadC1 N jL (unicastLayerLinearDecode (hkr jL) (α jL)
      (fun e' ↦ eK.symm ((y₁ + y₂) e'))) i = _
    rw [hSadd, unicastLayerLinearDecode_add]; rfl
  · intro s y; ext i; let jL : Fin c := ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
    change unpadC1 N jL (unicastLayerLinearDecode (hkr jL) (α jL)
      (fun e' ↦ eK.symm ((s • y) e'))) i = _
    rw [hSsmul, unicastLayerLinearDecode_smul]; exact (Algebra.smul_def s _).symm
private lemma packPayload_add {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (m₁ m₂ : Fin (mMsgC2 N) → K) (L₁ L₂ : ∀ j : Fin c, MaskC2 N K j) :
    ∀ (d : ℕ) (j : Fin c), c - 1 - j.val = d →
      packPayload N (m₁ + m₂) (L₁ + L₂) j = packPayload N m₁ L₁ j + packPayload N m₂ L₂ j := by
  intro d; induction d with
  | zero =>
      intro j hj; have hjL : j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ :=
        Fin.ext (by have := j.isLt; dsimp; omega)
      subst hjL; rw [packPayload_last, packPayload_last, packPayload_last, map_add]
  | succ d ih =>
      intro j hj; have hlt : j.val + 1 < c := by omega
      rw [packPayload_lt N _ _ j hlt, packPayload_lt N _ _ j hlt, packPayload_lt N _ _ j hlt,
        ih ⟨j.val + 1, hlt⟩ (by dsimp; omega), Pi.add_apply, ← Prod.mk_add_mk, map_add]
private lemma packPayload_smul {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (a : K) (m : Fin (mMsgC2 N) → K) (L : ∀ j : Fin c, MaskC2 N K j) :
    ∀ (d : ℕ) (j : Fin c), c - 1 - j.val = d →
      packPayload N (a • m) (a • L) j = a • packPayload N m L j := by
  intro d; induction d with
  | zero =>
      intro j hj; have hjL : j = ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩ :=
        Fin.ext (by have := j.isLt; dsimp; omega)
      subst hjL; rw [packPayload_last, packPayload_last, map_smul]
  | succ d ih =>
      intro j hj; have hlt : j.val + 1 < c := by omega
      rw [packPayload_lt N _ _ j hlt, packPayload_lt N _ _ j hlt,
        ih ⟨j.val + 1, hlt⟩ (by dsimp; omega), Pi.smul_apply, ← Prod.smul_mk, map_smul]
private lemma layerEncK_smul {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (α : ∀ j : Fin c, Fin (N.k j) → K) (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (a : K) (P : PayloadC2 N K j) (L : MaskC2 N K j) :
    layerEncK N α hkr j (a • P) (a • L) = a • layerEncK N α hkr j P L := by
  ext e b; dsimp only [layerEncK, Pi.smul_apply]; split_ifs
  · exact congrFun (unicastLayerLinearEncode_smul (hkr j) (α j) a _ _) e
  · simp
private lemma layerDecK_smul {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (α : ∀ j : Fin c, Fin (N.k j) → K) (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (a : K) (y : Fin (N.k j) → Fin (tMaxC2 N) → K) :
    layerDecK N α hkr j (a • y) = a • layerDecK N α hkr j y := by
  ext b l; exact congrFun (unicastLayerLinearDecode_smul (hkr j) (α j) a _) l
private lemma relayEncK_smul {c : ℕ} [NeZero c] (N : UnicastRelayNetwork c) {K : Type} [Field K]
    (α : ∀ j : Fin c, Fin (N.k j) → K) (hkr : ∀ j : Fin c, N.r j < N.k j) (j : Fin c)
    (hj : 0 < j.val) (a : K)
    (y : Fin (N.k ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) → Fin (tMaxC2 N) → K) :
    relayEncK N α hkr j hj (a • y) = a • relayEncK N α hkr j hj y := by
  dsimp only [relayEncK]
  rw [layerDecK_smul, map_smul, Prod.smul_fst, Prod.smul_snd, layerEncK_smul]
private lemma eBlockC2_add {c dExt : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    {A K : Type} [Field A] [Field K] [Algebra A K] (eK : K ≃ₗ[A] (Fin dExt → A))
    (f₁ f₂ : Fin (tMaxC2 N) → K) :
    eBlockC2 N eK.toEquiv (f₁ + f₂) = eBlockC2 N eK.toEquiv f₁ + eBlockC2 N eK.toEquiv f₂ := by
  ext t; change eK ((f₁ + f₂) (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 = _
  rw [Pi.add_apply, map_add]; rfl
private lemma eBlockC2_smul {c dExt : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    {A K : Type} [Field A] [Field K] [Algebra A K] (eK : K ≃ₗ[A] (Fin dExt → A))
    (s : A) (f : Fin (tMaxC2 N) → K) :
    eBlockC2 N eK.toEquiv ((algebraMap A K s) • f) = s • eBlockC2 N eK.toEquiv f := by
  ext t
  change eK (((algebraMap A K s) • f) (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2 = _
  rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
private instance addCommGroupNodeRandC2 {c : ℕ} (N : UnicastRelayNetwork c) {K : Type}
    [AddCommGroup K] : ∀ j : Fin c, AddCommGroup (nodeRandC2 N K j)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup (∀ i : Fin c, MaskC2 N K i))
  | ⟨_ + 1, _⟩ => inferInstanceAs (AddCommGroup PUnit)
private instance moduleNodeRandC2 {c : ℕ} (N : UnicastRelayNetwork c) {A K : Type}
    [Field A] [Field K] [Algebra A K] :
    ∀ j : Fin c, @Module A (nodeRandC2 N K j) _ (addCommGroupNodeRandC2 N j).toAddCommMonoid
  | ⟨0, _⟩ => inferInstanceAs (Module A (∀ i : Fin c, MaskC2 N K i))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Module A PUnit)
private lemma codeC2_isLinearCode {c dExt : ℕ} [NeZero c] (N : UnicastRelayNetwork c)
    {A K : Type} [Field A] [Field K] [Fintype K] [Algebra A K]
    (eK : K ≃ₗ[A] (Fin dExt → A)) (α : ∀ j : Fin c, Fin (N.k j) → K)
    (hkr : ∀ j : Fin c, N.r j < N.k j) : (codeC2 N eK.toEquiv α hkr).IsLinearCode A := by
  have hBadd : ∀ {m} (y₁ y₂ : Fin m → Fin (tMaxC2 N * dExt) → A),
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((y₁ + y₂) e')) =
        (fun e' ↦ (eBlockC2 N eK.toEquiv).symm (y₁ e')) +
        (fun e' ↦ (eBlockC2 N eK.toEquiv).symm (y₂ e')) := fun _ _ ↦ funext fun e' ↦
    (eBlockC2 N eK.toEquiv).injective (by simp only [Pi.add_apply, eBlockC2_add,
      Equiv.apply_symm_apply])
  have hBsmul : ∀ {m} (s : A) (y : Fin m → Fin (tMaxC2 N * dExt) → A),
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((s • y) e')) =
        (algebraMap A K s) • (fun e' ↦ (eBlockC2 N eK.toEquiv).symm (y e')) := fun s _ ↦
    funext fun e' ↦ (eBlockC2 N eK.toEquiv).injective
      (by simp only [Pi.smul_apply, eBlockC2_smul, Equiv.apply_symm_apply])
  refine ⟨inferInstance, inferInstance, addCommGroupNodeRandC2 N, moduleNodeRandC2 N,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m₁ m₂ L₁ L₂; ext e t
    let L₁' : ∀ i : Fin c, MaskC2 N K i := L₁; let L₂' : ∀ i : Fin c, MaskC2 N K i := L₂
    change eBlockC2 N eK.toEquiv (layerEncK N α hkr 0
      (packPayload N (m₁ + m₂) (L₁' + L₂') 0) ((L₁' + L₂') 0) e) t = _
    rw [packPayload_add N m₁ m₂ L₁' L₂' (c - 1 - (0 : Fin c).val) 0 rfl, Pi.add_apply,
      layerEncK_add, Pi.add_apply, eBlockC2_add]; rfl
  · intro s m L; ext e t; let L' : ∀ i : Fin c, MaskC2 N K i := L
    have hL : s • L' = (algebraMap A K s) • L' :=
      funext fun i ↦ funext fun b ↦ funext fun u ↦ Algebra.smul_def s (L' i b u)
    change eBlockC2 N eK.toEquiv (layerEncK N α hkr 0
      (packPayload N (s • m) (s • L') 0) ((s • L') 0) e) t = _
    rw [alg_smul_fun (A := A) s m, hL,
      packPayload_smul N (algebraMap A K s) m L' (c - 1 - (0 : Fin c).val) 0 rfl,
      Pi.smul_apply, layerEncK_smul, Pi.smul_apply, eBlockC2_smul]; rfl
  · intro j hj y₁ y₂ _ _; ext e t
    change eBlockC2 N eK.toEquiv (relayEncK N α hkr j hj
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((y₁ + y₂) e')) e) t = _
    rw [hBadd, relayEncK_add, Pi.add_apply, eBlockC2_add]; rfl
  · intro j hj s y _; ext e t
    change eBlockC2 N eK.toEquiv (relayEncK N α hkr j hj
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((s • y) e')) e) t = _
    rw [hBsmul, relayEncK_smul, Pi.smul_apply, eBlockC2_smul]; rfl
  · intro y₁ y₂
    change lastPayloadEquiv N (layerDecK N α hkr ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((y₁ + y₂) e'))) = _
    rw [hBadd, layerDecK_add, map_add]
  · intro s y
    change lastPayloadEquiv N (layerDecK N α hkr ⟨c - 1, Nat.sub_lt (NeZero.pos c) Nat.one_pos⟩
      (fun e' ↦ (eBlockC2 N eK.toEquiv).symm ((s • y) e'))) = _
    rw [hBsmul, layerDecK_smul, map_smul]; exact (alg_smul_fun s _).symm

end LinearAchievability

/-- Over any finite field `A` of cardinality `N.q`, there exists an `A`-linear, zero-error,
adaptive+active secret $n$-shot operational code ($n > 0$) attaining rate `N.capacityFormula1`. -/
theorem exists_linearCode_achieving_capacityFormula1 {c : ℕ} [NeZero c]
    (N : UnicastRelayNetwork c) (A : Type) [Field A] [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ n > 0, ∃ C : UnicastRelayCode N A n,
      C.IsLinearCode A ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧
        C.rate = N.capacityFormula1 := by
  by_cases hkr : ∀ j : Fin c, N.r j < N.k j
  · obtain ⟨dExt, hdExt, K, _, _, _, eK, α, hα⟩ := exists_extField_linear_data N A hcardA
    exact ⟨dExt, hdExt, codeC1 N eK.toEquiv α hkr, codeC1_isLinearCode N eK α hkr,
      codeC1_isCorrect N eK.toEquiv α hkr hα, codeC1_isAdaptiveActiveSecret N eK.toEquiv α hkr hα,
      codeC1_rate N eK.toEquiv α hcardA hdExt hkr⟩
  · push Not at hkr; obtain ⟨j₀, hj₀⟩ := hkr
    rw [capacityFormula1_eq_zero_of_exists_eq N (le_antisymm (N.r_le_k j₀) hj₀)]
    obtain ⟨n, hn, C, hlin, _, hc, hs, hr⟩ := exists_zero_rate_linear_code N A
    exact ⟨n, hn, C, hlin, hc, hs, hr⟩

/-- Over any finite field `A` of cardinality `N.q`, there exists an `A`-linear, zero-error,
adaptive+active secret $n$-shot operational code ($n > 0$) without intermediate randomness attaining
rate `N.capacityFormula2`. -/
theorem exists_linearCode_achieving_capacityFormula2 {c : ℕ} [NeZero c]
    (N : UnicastRelayNetwork c) (A : Type) [Field A] [Fintype A] (hcardA : Fintype.card A = N.q) :
    ∃ n > 0, ∃ C : UnicastRelayCode N A n,
      C.IsLinearCode A ∧ C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsAdaptiveActiveSecret ∧
        C.rate = N.capacityFormula2 := by
  by_cases hkr : ∀ j : Fin c, N.r j < N.k j
  · obtain ⟨dExt, hdExt, K, _, _, _, eK, α, hα⟩ := exists_extField_linear_data N A hcardA
    exact ⟨tMaxC2 N * dExt, Nat.mul_pos (tMaxC2_pos N hkr) hdExt, codeC2 N eK.toEquiv α hkr,
      codeC2_isLinearCode N eK α hkr, codeC2_noIntermediateRand N eK.toEquiv α hkr,
      codeC2_isCorrect N eK.toEquiv α hkr hα, codeC2_isAdaptiveActiveSecret N eK.toEquiv α hkr hα,
      codeC2_rate N eK.toEquiv α hcardA hdExt hkr⟩
  · push Not at hkr; obtain ⟨j₀, hj₀⟩ := hkr
    rw [capacityFormula2_eq_zero_of_exists_eq N (le_antisymm (N.r_le_k j₀) hj₀)]
    exact exists_zero_rate_linear_code N A

/-- Unconditional non-vacuity witness: there exist a $2$-layer unicast relay network `N`, a finite
field `A` of cardinality `N.q`, and zero-error, adaptive+active secret `A`-linear codes attaining
the strict separation `N.capacityFormula2 = 1 / 2 < 1 = N.capacityFormula1`. -/
theorem exists_nonvacuous_unicastRelayNetwork_and_linearCodes :
    ∃ (N : UnicastRelayNetwork 2) (A : Type) (_ : Field A) (_ : Fintype A),
      Fintype.card A = N.q ∧ N.capacityFormula2 = 1 / 2 ∧ N.capacityFormula1 = 1 ∧
      N.capacityFormula2 < N.capacityFormula1 ∧
      (∃ n₁ > 0, ∃ C₁ : UnicastRelayCode N A n₁,
        C₁.IsLinearCode A ∧ C₁.IsCorrect ∧ C₁.IsAdaptiveActiveSecret ∧ C₁.rate = 1) ∧
      (∃ n₂ > 0, ∃ C₂ : UnicastRelayCode N A n₂,
        C₂.IsLinearCode A ∧ C₂.NoIntermediateRand ∧ C₂.IsCorrect ∧
          C₂.IsAdaptiveActiveSecret ∧ C₂.rate = 1 / 2) := by
  let N : UnicastRelayNetwork 2 :=
    ⟨2, le_rfl, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ by decide, fun _ ↦ by decide⟩
  have hcard : Fintype.card (ZMod 2) = N.q := ZMod.card 2
  have hr1 : ∀ j : Fin 2, N.layerRate1 j = 1 := fun j ↦ by
    rw [UnicastRelayNetwork.layerRate1_def]; dsimp only [N]
    rw [Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne']; norm_num
  have hr20 : N.layerRate2 0 = 1 / 2 := by
    rw [UnicastRelayNetwork.layerRate2_def, hr1 0, one_mul,
      show Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} by decide,
      Finset.prod_singleton, UnicastRelayNetwork.layerFactor_def]; norm_num [N]
  have hC1 : N.capacityFormula1 = 1 := le_antisymm
    (by linarith [N.capacityFormula1_le_layerRate1 0, hr1 0])
    (by rw [UnicastRelayNetwork.capacityFormula1_def, Finset.le_inf'_iff]; intro j _; rw [hr1 j])
  have hC2 : N.capacityFormula2 = 1 / 2 := le_antisymm
    (by linarith [N.capacityFormula2_le_layerRate2 0, hr20])
    (by rw [UnicastRelayNetwork.capacityFormula2_def, Finset.le_inf'_iff]; intro j _; fin_cases j
        · exact hr20 ▸ le_rfl
        · change 1 / 2 ≤ N.layerRate2 1; rw [UnicastRelayNetwork.layerRate2_def, hr1 1,
            show Finset.univ.filter (fun m : Fin 2 ↦ (1 : Fin 2) < m) = ∅ by decide,
            Finset.prod_empty, mul_one]; norm_num)
  obtain ⟨n₁, hn₁, C₁, hlin₁, hc₁, hs₁, hr₁⟩ :=
    exists_linearCode_achieving_capacityFormula1 N (ZMod 2) hcard
  obtain ⟨n₂, hn₂, C₂, hlin₂, hno₂, hc₂, hs₂, hr₂⟩ :=
    exists_linearCode_achieving_capacityFormula2 N (ZMod 2) hcard
  exact ⟨N, ZMod 2, inferInstance, inferInstance, hcard, hC2, hC1, by linarith,
    ⟨n₁, hn₁, C₁, hlin₁, hc₁, hs₁, hr₁.trans hC1⟩,
    ⟨n₂, hn₂, C₂, hlin₂, hno₂, hc₂, hs₂, hr₂.trans hC2⟩⟩

end Papers.arxiv_2311_10297

end
