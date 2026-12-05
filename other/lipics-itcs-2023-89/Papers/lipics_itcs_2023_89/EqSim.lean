module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.Blocky
public import Papers.lipics_itcs_2023_89.EqualityChar
import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic

/-!
# Equality-Oracle Hashing Simulations into `MA^{cc}` and `BPP^{cc}`

This module formalizes the standard random-hashing simulations of Equality-oracle communication
protocols needed for Theorem 4 of Pitassi–Shirley–Shraibman (ITCS 2023):

* `maComplexity_le_existsEqComplexity_add_two`: `MA^{cc}(F) ≤ ∃·EQ^{cc}(F) + 2`.
* `classUPEQcc_subset_classMAcc`: `UP^{EQcc} ⊆ MA^{cc}` (via Theorem 2 / Corollary 3).
* `bppComplexity_le_of_eqProtocol`: simulating any `P^{EQcc}` protocol of depth `d` in `BPP^{cc}`
  with depth `(Nat.clog 2 (4 * (d + 1)) + 1) * d`.
* `classPEQcc_subset_classBPPcc` and `classPEQcc_subset_classcoMAcc`:
  `P^{EQcc} ⊆ BPP^{cc} ⊆ coMA^{cc}`.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication Cslib.Probability

private def aliceBits {X Y Z : Type*} :
    {k : ℕ} → (X → BitString k) → (BitString k → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont Fin.elim0
  | _ + 1, send, cont =>
      Protocol.alice (fun x => send x 0)
        (aliceBits (fun x i => send x i.succ) (fun s => cont (Fin.cons false s)))
        (aliceBits (fun x i => send x i.succ) (fun s => cont (Fin.cons true s)))

private theorem run_aliceBits {X Y Z : Type*} :
    ∀ {k : ℕ} (send : X → BitString k) (cont : BitString k → Protocol X Y Z) (x : X) (y : Y),
      (aliceBits send cont).run x y = (cont (send x)).run x y
  | 0, send, cont, x, y => by
      have h0 : send x = Fin.elim0 := funext fun i => i.elim0
      rw [h0]; rfl
  | _ + 1, send, cont, x, y => by
      simp only [aliceBits, Protocol.run_alice]
      cases hs : send x 0
      · simp only [Bool.cond_false, run_aliceBits]
        congr 2; ext i
        exact Fin.cases hs.symm (fun _ => rfl) i
      · simp only [Bool.cond_true, run_aliceBits]
        congr 2; ext i
        exact Fin.cases hs.symm (fun _ => rfl) i

private theorem depth_aliceBits {X Y Z : Type*} :
    ∀ {k : ℕ} (send : X → BitString k) (cont : BitString k → Protocol X Y Z) {d : ℕ},
      (∀ s, (cont s).depth ≤ d) → (aliceBits send cont).depth ≤ k + d
  | 0, _, cont, d, hc => by simpa [aliceBits] using hc Fin.elim0
  | _ + 1, send, cont, d, hc => by
      simp only [aliceBits, Protocol.depth_alice]
      have h0 : (aliceBits (fun x i => send x i.succ)
          (fun s => cont (Fin.cons false s))).depth ≤ _ + d :=
        depth_aliceBits _ _ fun s => hc (Fin.cons false s)
      have h1 : (aliceBits (fun x i => send x i.succ)
          (fun s => cont (Fin.cons true s))).depth ≤ _ + d :=
        depth_aliceBits _ _ fun s => hc (Fin.cons true s)
      omega

private theorem hash_collision_measure {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (k : ℕ)
    (u v : Ω) :
    ((PMF.uniformOfFintype (Ω → BitString k)).toOuterMeasure {h | h u = h v}).toReal =
      if u = v then 1 else ((2 : ℝ)⁻¹) ^ k := by
  classical
  let μ := PMF.uniformOfFintype (Ω → BitString k)
  by_cases huv : u = v
  · subst huv
    have hset : {h : Ω → BitString k | h u = h u} = Set.univ := by ext h; simp
    rw [hset]
    simp
  · simp only [huv, ↓reduceIte]
    let e : (Ω → BitString k) ≃ BitString k × ({ω : Ω // ω ≠ u} → BitString k) :=
      { toFun := fun h => (h u, fun ω => h ω.1)
        invFun := fun p ω => if hω : ω = u then p.1 else p.2 ⟨ω, hω⟩
        left_inv := fun h => by
          ext ω i
          by_cases hω : ω = u
          · subst hω; simp
          · simp [hω]
        right_inv := fun ⟨c, g⟩ => by
          ext ω i
          · simp
          · simp [ω.2] }
    let Ω' := {ω : Ω // ω ≠ u}
    let G := Ω' → BitString k
    have hcard_total : Fintype.card (Ω → BitString k) = 2 ^ k * Fintype.card G := by
      have h := Fintype.card_congr e
      rw [Fintype.card_prod, BitString.card] at h
      exact h
    let S : Finset (Ω → BitString k) := Finset.univ.filter fun h => h u = h v
    have hS_card : S.card = Fintype.card G := by
      let φ : G → {h : Ω → BitString k // h ∈ S} := fun g =>
        ⟨e.symm (g ⟨v, Ne.symm huv⟩, g), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [e, Ne.symm huv]⟩⟩
      let ψ : {h : Ω → BitString k // h ∈ S} → G := fun h ω => h.1 ω.1
      have heq : Fintype.card G = Fintype.card {h : Ω → BitString k // h ∈ S} :=
        Fintype.card_congr
          { toFun := φ
            invFun := ψ
            left_inv := fun g => by
              ext ω i
              simp [φ, ψ, e, ω.2]
            right_inv := fun ⟨h, hh⟩ => by
              have hh' : h u = h v := (Finset.mem_filter.mp hh).2
              apply Subtype.ext
              ext ω i
              dsimp only [φ, ψ, e, Equiv.coe_fn_symm_mk]
              by_cases hω : ω = u
              · subst hω; simp [hh']
              · simp [hω] }
      simpa using heq.symm
    have hmeas : (μ.toOuterMeasure {h | h u = h v}).toReal =
        (S.card : ℝ) / (Fintype.card (Ω → BitString k) : ℝ) := by
      rw [PMF.toOuterMeasure_apply]
      have htsum : (∑' h : Ω → BitString k,
          ({h' : Ω → BitString k | h' u = h' v}).indicator μ h) =
          (S.card : ENNReal) * (Fintype.card (Ω → BitString k) : ENNReal)⁻¹ := by
        rw [tsum_fintype]
        calc (∑ h : Ω → BitString k,
              ({h' : Ω → BitString k | h' u = h' v}).indicator μ h)
            = ∑ h : Ω → BitString k, if h ∈ S then μ h else 0 := by
                refine Finset.sum_congr rfl fun h _ => ?_
                by_cases hm : h u = h v <;> simp [S, hm]
          _ = ∑ h ∈ S, μ h := by rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ _h ∈ S, (Fintype.card (Ω → BitString k) : ENNReal)⁻¹ :=
                Finset.sum_congr rfl fun h _ => PMF.uniformOfFintype_apply h
          _ = (S.card : ENNReal) * (Fintype.card (Ω → BitString k) : ENNReal)⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
      rw [htsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hmeas, hS_card, hcard_total]
    push_cast
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := G)
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (Fintype.card G : ℝ), mul_assoc,
      mul_inv_cancel₀ hG_pos.ne', mul_one, inv_pow]

/-- **Random-hash simulation of `∃·EQ^{cc}` in `MA^{cc}`**:
`MA^{cc}(F) ≤ ∃·EQ^{cc}(F) + 2` for finite domains. -/
theorem maComplexity_le_existsEqComplexity_add_two {X Y : Type*} [Finite X] [Finite Y]
    (F : X → Y → Bool) :
    maComplexity F ≤ existsEqComplexity F + 2 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  by_cases htop : existsEqComplexity F = ⊤
  · simp [htop]
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
  have hle : existsEqComplexity F ≤ c := hc.symm.le
  obtain ⟨π, hrun, hcost⟩ :=
    (ENat.iInf_subtype_natCast_le_natCast_iff (d := ManyOneEqProtocol.cost)).mp hle
  let Ω := Option (X ⊕ Y)
  let _ : DecidableEq Ω := Classical.decEq Ω
  let μH := PMF.uniformOfFintype (Ω → BitString 2)
  let protOfHash : BitString π.witnessBits → (Ω → BitString 2) → Protocol X Y Bool :=
    fun w h => aliceBits (fun x => h (π.fX w x))
      (fun msg => Protocol.bob (fun y => decide (msg = h (π.fY w y)))
        (Protocol.output false) (Protocol.output true))
  have hrun_hash (w : BitString π.witnessBits) (h : Ω → BitString 2) (x : X) (y : Y) :
      (protOfHash w h).run x y = decide (h (π.fX w x) = h (π.fY w y)) := by
    dsimp only [protOfHash]
    rw [run_aliceBits, Protocol.run_bob, Protocol.run_output, Protocol.run_output]
    cases decide (h (π.fX w x) = h (π.fY w y)) <;> rfl
  have hdepth_hash (w : BitString π.witnessBits) (h : Ω → BitString 2) :
      (protOfHash w h).depth ≤ 3 := by
    refine (depth_aliceBits _ _ (d := 1) fun _ => by simp).trans (by omega)
  let πMA : MaProtocol X Y :=
    { witnessBits := π.witnessBits
      verifierDepth := 3
      verifiers := fun w => μH.map (protOfHash w)
      depth_le := fun w => by
        rw [PublicCoin.depth_le_iff]
        intro q hq
        obtain ⟨h, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        exact_mod_cast hdepth_hash w h }
  have hcomp : πMA.Computes F := by
    intro x y
    have hacc (w : BitString π.witnessBits) :
        πMA.acceptProb w x y =
          if π.fX w x = π.fY w y then 1 else (1 : ℝ) / 4 := by
      have h1 : πMA.acceptProb w x y =
          ((μH.map (protOfHash w)).toOuterMeasure {q | q.run x y = true}).toReal := by
        have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
          (μH.map (protOfHash w)) {q : Protocol X Y Bool | q.run x y ≠ true}
        have hcomp_set : ({q : Protocol X Y Bool | q.run x y ≠ true})ᶜ =
            {q : Protocol X Y Bool | q.run x y = true} := by ext q; simp
        rw [hcomp_set] at hsum
        have herr : PublicCoin.errorProb (μH.map (protOfHash w))
            (fun _ _ b => b = true) x y =
            ((μH.map (protOfHash w)).toOuterMeasure {q | q.run x y ≠ true}).toReal := rfl
        rw [MaProtocol.acceptProb_eq]
        change 1 - ((μH.map (protOfHash w)).toOuterMeasure {q | q.run x y ≠ true}).toReal =
            ((μH.map (protOfHash w)).toOuterMeasure {q | q.run x y = true}).toReal
        linarith
      rw [h1, PMF.toOuterMeasure_map_apply]
      have hpre : (protOfHash w) ⁻¹' {q | q.run x y = true} =
          {h : Ω → BitString 2 | h (π.fX w x) = h (π.fY w y)} := by
        ext h
        simp [hrun_hash]
      rw [hpre, hash_collision_measure 2 (π.fX w x) (π.fY w y)]
      split_ifs <;> norm_num
    constructor
    · intro hT
      have hrun_T : π.run x y = true := by simpa [hrun] using hT
      obtain ⟨w, hw⟩ := (π.run_eq_true_iff x y).mp hrun_T
      refine ⟨w, ?_⟩
      simp only [hacc w, hw, ↓reduceIte]
      norm_num
    · intro hF w
      have hrun_F : π.run x y = false := by simpa [hrun] using hF
      have hne : π.fX w x ≠ π.fY w y := fun heq => by
        have : π.run x y = true := (π.run_eq_true_iff x y).mpr ⟨w, heq⟩
        rw [hrun_F] at this
        exact Bool.false_ne_true this
      simp only [hacc w, hne, ↓reduceIte]
      norm_num
  have hle_ma : maComplexity F ≤ (πMA.cost : ℕ∞) := maComplexity_le_cost hcomp
  have hcost_le : πMA.cost ≤ c + 2 := by
    have hp : π.cost ≤ c := hcost
    rw [MaProtocol.cost_eq]
    rw [ManyOneEqProtocol.cost_eq] at hp
    dsimp only [πMA]
    omega
  refine hle_ma.trans (le_trans (Nat.cast_le.mpr hcost_le) ?_)
  rw [← hc]
  push_cast
  rfl

/-- `UP^{EQcc} ⊆ MA^{cc}` (via Theorem 2 / Corollary 3:
`UP^{EQcc} = U·EQ^{cc} ⊆ ∃·EQ^{cc} ⊆ MA^{cc}`). -/
theorem classUPEQcc_subset_classMAcc : ClassUPEQcc ⊆ ClassMAcc := by
  intro F hF
  have hUEQ : F ∈ ClassUEQcc := corollary3_classUPEQcc_eq_classUEQcc ▸ hF
  obtain ⟨C, k, hbound⟩ := hUEQ
  refine ⟨C + 2, k, fun n => ?_⟩
  have hex : existsEqComplexity (F n) ≤ uEqComplexity (F n) :=
    existsEqComplexity_le_uEqComplexity (F n)
  have hma : maComplexity (F n) ≤ existsEqComplexity (F n) + 2 :=
    maComplexity_le_existsEqComplexity_add_two (F n)
  have hbound' : existsEqComplexity (F n) + 2 ≤
      ((C * (Nat.clog 2 (n + 2)) ^ k + 2 : ℕ) : ℕ∞) := by
    have h1 : existsEqComplexity (F n) + 2 ≤ ((C * (Nat.clog 2 (n + 2)) ^ k : ℕ) : ℕ∞) + 2 :=
      add_le_add (hex.trans (hbound n)) le_rfl
    simpa [Nat.cast_add] using h1
  refine hma.trans (hbound'.trans ?_)
  have hc1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos one_lt_two (by omega)
  have hpow1 : 1 ≤ (Nat.clog 2 (n + 2)) ^ k := Nat.one_le_pow k _ hc1
  have hnat : C * (Nat.clog 2 (n + 2)) ^ k + 2 ≤ (C + 2) * (Nat.clog 2 (n + 2)) ^ k := by
    nlinarith
  exact_mod_cast hnat

private noncomputable def simEq {X Y Z : Type*} [Fintype X] [Fintype Y]
    (k : ℕ) : EqProtocol X Y Z → PublicCoin X Y Z
  | .output z => PMF.pure (Protocol.output z)
  | .query fX fY p₀ p₁ =>
      let _ : DecidableEq (Option (X ⊕ Y)) := Classical.decEq _
      (PMF.uniformOfFintype (Option (X ⊕ Y) → BitString k)).bind fun h =>
        (simEq k p₀).bind fun q₀ =>
          (simEq k p₁).map fun q₁ =>
            aliceBits (fun x => h (fX x))
              (fun msg => Protocol.bob (fun y => decide (msg = h (fY y))) q₀ q₁)

private theorem depth_simEq_le {X Y Z : Type*} [Fintype X] [Fintype Y] (k : ℕ)
    (p : EqProtocol X Y Z) {q : Protocol X Y Z} (hq : q ∈ (simEq k p).support) :
    q.depth ≤ (k + 1) * p.depth := by
  induction p generalizing q with
  | output z =>
      have hq' : q = Protocol.output z := by
        simpa [simEq] using hq
      subst hq'
      simp
  | query fX fY p₀ p₁ ih₀ ih₁ =>
      classical
      dsimp only [simEq] at hq
      rw [PMF.mem_support_bind_iff] at hq
      obtain ⟨h, _, hq⟩ := hq
      rw [PMF.mem_support_bind_iff] at hq
      obtain ⟨q₀, hq₀, hq⟩ := hq
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨q₁, hq₁, rfl⟩ := hq
      have d₀ := ih₀ hq₀
      have d₁ := ih₁ hq₁
      have hbob : ∀ msg : BitString k,
          (Protocol.bob (fun y => decide (msg = h (fY y))) q₀ q₁).depth ≤
            (k + 1) * max p₀.depth p₁.depth + 1 := fun msg => by
        rw [Protocol.depth_bob]
        have hm0 : q₀.depth ≤ (k + 1) * max p₀.depth p₁.depth :=
          d₀.trans (Nat.mul_le_mul_left _ (le_max_left _ _))
        have hm1 : q₁.depth ≤ (k + 1) * max p₀.depth p₁.depth :=
          d₁.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
        omega
      refine (depth_aliceBits _ _ hbob).trans ?_
      rw [EqProtocol.depth_query]
      ring_nf
      exact le_rfl

private theorem errorProb_simEq_le {X Y Z : Type*} [Fintype X] [Fintype Y]
    (k : ℕ) (p : EqProtocol X Y Z) (x : X) (y : Y) :
    ((simEq k p).toOuterMeasure {q | q.run x y ≠ p.run x y}).toReal ≤
      (p.depth : ℝ) * ((2 : ℝ)⁻¹) ^ k := by
  classical
  have toOuter_ne_top : ∀ (μ : PublicCoin X Y Z) (s : Set (Protocol X Y Z)),
      μ.toOuterMeasure s ≠ ⊤ := fun μ s =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [← (μ.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)]
      exact μ.toOuterMeasure.mono (Set.subset_univ s)
  induction p with
  | output z =>
      have hset : {q : Protocol X Y Z | q.run x y ≠ (EqProtocol.output z).run x y} =
          {q : Protocol X Y Z | q.run x y ≠ z} := rfl
      have hzero : (simEq k (.output z)).toOuterMeasure {q | q.run x y ≠ z} = 0 := by
        simp [simEq, PMF.toOuterMeasure_pure_apply]
      rw [hset, hzero, ENNReal.toReal_zero]
      positivity
  | query fX fY p₀ p₁ ih₀ ih₁ =>
      let Ω := Option (X ⊕ Y)
      let _ : DecidableEq Ω := Classical.decEq Ω
      let μH := PMF.uniformOfFintype (Ω → BitString k)
      have hμ1 : ∑ h : Ω → BitString k, μH h = 1 := by
        simpa [tsum_fintype] using μH.tsum_coe
      have hsum1 : ∑ h : Ω → BitString k, (μH h).toReal = 1 := by
        rw [← ENNReal.toReal_sum fun h _ => μH.apply_ne_top h, hμ1, ENNReal.toReal_one]
      let step : (Ω → BitString k) → Protocol X Y Z → Protocol X Y Z → Protocol X Y Z :=
        fun h q₀ q₁ =>
          aliceBits (fun x' => h (fX x'))
            (fun msg => Protocol.bob (fun y' => decide (msg = h (fY y'))) q₀ q₁)
      have hstep_run (h : Ω → BitString k) (q₀ q₁ : Protocol X Y Z) :
          (step h q₀ q₁).run x y =
            if h (fX x) = h (fY y) then q₁.run x y else q₀.run x y := by
        dsimp only [step]
        rw [run_aliceBits, Protocol.run_bob]
        by_cases heq : h (fX x) = h (fY y)
        · simp [heq]
        · simp [heq]
      let target := (EqProtocol.query fX fY p₀ p₁).run x y
      let inner (h : Ω → BitString k) : PublicCoin X Y Z :=
        (simEq k p₀).bind fun q₀ => (simEq k p₁).map fun q₁ => step h q₀ q₁
      have hbind : (simEq k (.query fX fY p₀ p₁)).toOuterMeasure {q | q.run x y ≠ target} =
          ∑ h : Ω → BitString k, μH h * (inner h).toOuterMeasure {q | q.run x y ≠ target} := by
        change ((μH.bind inner).toOuterMeasure {q | q.run x y ≠ target}) = _
        rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
      have htoReal : ((simEq k (.query fX fY p₀ p₁)).toOuterMeasure
          {q | q.run x y ≠ target}).toReal =
          ∑ h : Ω → BitString k,
            (μH h).toReal * ((inner h).toOuterMeasure {q | q.run x y ≠ target}).toReal := by
        rw [hbind, ENNReal.toReal_sum fun h _ =>
          ENNReal.mul_ne_top (μH.apply_ne_top h) (toOuter_ne_top (inner h) _)]
        refine Finset.sum_congr rfl fun h _ => ENNReal.toReal_mul
      by_cases hf : fX x = fY y
      · have htgt : target = p₁.run x y := by simp [target, hf]
        have hterm (h : Ω → BitString k) :
            (inner h).toOuterMeasure {q | q.run x y ≠ target} =
              (simEq k p₁).toOuterMeasure {q₁ | q₁.run x y ≠ p₁.run x y} := by
          have heq : h (fX x) = h (fY y) := congrArg h hf
          dsimp only [inner]
          rw [PMF.toOuterMeasure_bind_apply]
          have hsub (q₀ : Protocol X Y Z) :
              ((simEq k p₁).map (step h q₀)).toOuterMeasure {q | q.run x y ≠ target} =
                (simEq k p₁).toOuterMeasure {q₁ | q₁.run x y ≠ p₁.run x y} := by
            rw [PMF.toOuterMeasure_map_apply]
            congr 1
            ext q₁
            simp [hstep_run, heq, htgt]
          simp_rw [hsub, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        rw [htoReal]
        simp_rw [hterm, ← Finset.sum_mul]
        rw [hsum1, one_mul]
        refine ih₁.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [EqProtocol.depth_query]
        exact_mod_cast Nat.le_succ_of_le (le_max_right p₀.depth p₁.depth)
      · have htgt : target = p₀.run x y := by simp [target, hf]
        have hterm_le (h : Ω → BitString k) :
            ((inner h).toOuterMeasure {q | q.run x y ≠ target}).toReal ≤
              if h (fX x) = h (fY y) then 1 else
                ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal := by
          by_cases heq : h (fX x) = h (fY y)
          · simp only [heq, ↓reduceIte]
            exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
          · simp only [heq, ↓reduceIte]
            have hinv : (inner h).toOuterMeasure {q | q.run x y ≠ target} =
                (simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y} := by
              dsimp only [inner]
              rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
              refine tsum_congr fun q₀ => ?_
              rw [PMF.toOuterMeasure_map_apply]
              have hpre : (step h q₀) ⁻¹' {q | q.run x y ≠ target} =
                  if q₀.run x y ≠ p₀.run x y then Set.univ else ∅ := by
                ext q₁
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, hstep_run, heq, ↓reduceIte, htgt]
                split_ifs with hq₀
                · simp [hq₀]
                · simp [hq₀]
              rw [hpre]
              split_ifs with hq₀
              · have huniv : (simEq k p₁).toOuterMeasure Set.univ = 1 :=
                  (PMF.toOuterMeasure_apply_eq_one_iff (simEq k p₁) Set.univ).2 (Set.subset_univ _)
                rw [huniv, mul_one, Set.indicator_of_mem hq₀]
              · rw [MeasureTheory.measure_empty, mul_zero, Set.indicator_of_notMem hq₀]
            rw [hinv]
        have hsum_le : ((simEq k (.query fX fY p₀ p₁)).toOuterMeasure
            {q | q.run x y ≠ target}).toReal ≤
            ∑ h : Ω → BitString k, (μH h).toReal *
              (if h (fX x) = h (fY y) then (1 : ℝ) else
                ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal) := by
          rw [htoReal]
          exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hterm_le h)
            ENNReal.toReal_nonneg
        have hcol : (∑ h : Ω → BitString k, (μH h).toReal *
            (if h (fX x) = h (fY y) then (1 : ℝ) else 0)) = ((2 : ℝ)⁻¹) ^ k := by
          have h0 := hash_collision_measure (Ω := Ω) k (fX x) (fY y)
          simp only [hf, ↓reduceIte] at h0
          rw [← h0, PMF.toOuterMeasure_apply, tsum_fintype,
            ENNReal.toReal_sum fun h _ => by
              by_cases hc : h (fX x) = h (fY y) <;> simp [hc]]
          refine Finset.sum_congr rfl fun h _ => ?_
          by_cases hc : h (fX x) = h (fY y) <;> simp [hc, μH]
        have hsplit : (∑ h : Ω → BitString k, (μH h).toReal *
            (if h (fX x) = h (fY y) then (1 : ℝ) else
              ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal)) ≤
            ((2 : ℝ)⁻¹) ^ k +
              ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal := by
          have hpt (h : Ω → BitString k) :
              (μH h).toReal * (if h (fX x) = h (fY y) then (1 : ℝ) else
                ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal) ≤
                (μH h).toReal * (if h (fX x) = h (fY y) then (1 : ℝ) else 0) +
                (μH h).toReal *
                  ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal := by
            split_ifs
            · have hnn : 0 ≤ (μH h).toReal *
                  ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal :=
                mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
              linarith
            · linarith
          calc _ ≤ ∑ h : Ω → BitString k,
                  ((μH h).toReal * (if h (fX x) = h (fY y) then (1 : ℝ) else 0) +
                   (μH h).toReal *
                     ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal) :=
                Finset.sum_le_sum fun h _ => hpt h
            _ = (∑ h : Ω → BitString k, (μH h).toReal * (if h (fX x) = h (fY y) then 1 else 0)) +
                  (∑ h : Ω → BitString k, (μH h).toReal) *
                    ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal := by
                rw [Finset.sum_add_distrib, Finset.sum_mul]
            _ = ((2 : ℝ)⁻¹) ^ k +
                  ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal := by
                rw [hcol, hsum1, one_mul]
        calc ((simEq k (.query fX fY p₀ p₁)).toOuterMeasure {q | q.run x y ≠ target}).toReal
            ≤ ((2 : ℝ)⁻¹) ^ k +
                ((simEq k p₀).toOuterMeasure {q₀ | q₀.run x y ≠ p₀.run x y}).toReal :=
              hsum_le.trans hsplit
          _ ≤ ((2 : ℝ)⁻¹) ^ k + (p₀.depth : ℝ) * ((2 : ℝ)⁻¹) ^ k := by linarith [ih₀]
          _ = ((p₀.depth + 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ k := by push_cast; ring
          _ ≤ ((EqProtocol.query fX fY p₀ p₁).depth : ℝ) * ((2 : ℝ)⁻¹) ^ k := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [EqProtocol.depth_query]
              exact_mod_cast Nat.succ_le_succ (le_max_left p₀.depth p₁.depth)

/-- Every `P^{EQcc}` protocol of depth `d` yields a `BPP^{cc}` protocol of depth at most
`(Nat.clog 2 (4 * (d + 1)) + 1) * d`. -/
theorem bppComplexity_le_of_eqProtocol {X Y : Type*} [Finite X] [Finite Y]
    {F : X → Y → Bool} {p : EqProtocol X Y Bool} (hp : p.run = F) :
    bppComplexity F ≤ (((Nat.clog 2 (4 * (p.depth + 1)) + 1) * p.depth : ℕ) : ℕ∞) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let k := Nat.clog 2 (4 * (p.depth + 1))
  let μ := simEq k p
  have hsol : μ.Solves (1 / 3) (fun x y b => F x y = b) Set.univ Set.univ := by
    intro x _ y _
    have herr := errorProb_simEq_le k p x y
    have hrun_eq : p.run x y = F x y := congrFun (congrFun hp x) y
    have hprob_eq : μ.errorProb (fun x y b => F x y = b) x y =
        (μ.toOuterMeasure {q | q.run x y ≠ p.run x y}).toReal := by
      change (μ.toOuterMeasure {q | ¬(F x y = q.run x y)}).toReal = _
      congr 2; ext q; simp [hrun_eq, eq_comm]
    rw [hprob_eq]
    refine herr.trans ?_
    have h2k : 4 * (p.depth + 1) ≤ 2 ^ k := Nat.le_pow_clog one_lt_two _
    have h2kr : (4 : ℝ) * ((p.depth : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k
    have hinv : ((2 : ℝ)⁻¹) ^ k ≤ 1 / (4 * ((p.depth : ℝ) + 1)) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) h2kr
    have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg p.depth)
    have hle13 : (p.depth : ℝ) * (1 / (4 * ((p.depth : ℝ) + 1))) ≤ 1 / 3 := by
      have hpnn : (0 : ℝ) ≤ p.depth := Nat.cast_nonneg _
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hmul.trans hle13
  have hdepth : μ.depth ≤ (((k + 1) * p.depth : ℕ) : ℕ∞) := by
    rw [PublicCoin.depth_le_iff]
    intro q hq
    exact_mod_cast depth_simEq_le k p hq
  exact (bppComplexity_le_depth hsol).trans hdepth

/-- `P^{EQcc} ⊆ BPP^{cc}`. -/
theorem classPEQcc_subset_classBPPcc : ClassPEQcc ⊆ ClassBPPcc := by
  intro F ⟨C, k, hF⟩
  refine ⟨C * (C + k + 4), k + 1, fun n => ?_⟩
  have hpn : pEqComplexity (F n) ≤ ((C * (Nat.clog 2 (n + 2)) ^ k : ℕ) : ℕ∞) := hF n
  obtain ⟨p, hp_run, hp_depth⟩ := pEqComplexity_le_iff.mp hpn
  have hb := bppComplexity_le_of_eqProtocol hp_run
  refine hb.trans ?_
  set c := Nat.clog 2 (n + 2)
  have hc1 : 1 ≤ c := Nat.clog_pos one_lt_two (by omega)
  have hclog_le : Nat.clog 2 (4 * (p.depth + 1)) ≤ (C + k + 3) * c := by
    refine Nat.clog_le_of_le_pow ?_
    have h2 : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
    have hpow_ck : c ^ k ≤ (2 ^ c) ^ k := Nat.pow_le_pow_left h2 k
    have hpow_ck' : (2 ^ c) ^ k = 2 ^ (k * c) := by rw [← pow_mul, mul_comm]
    have hck1 : 1 ≤ c ^ k := Nat.one_le_pow k c hc1
    have hp1 : p.depth + 1 ≤ (C + 1) * c ^ k := by nlinarith
    have hC2 : C + 1 ≤ 2 ^ C := Nat.lt_two_pow_self
    have hprod : 4 * (p.depth + 1) ≤ 2 ^ 2 * 2 ^ C * 2 ^ (k * c) := by
      calc 4 * (p.depth + 1) ≤ 4 * ((C + 1) * c ^ k) := by omega
        _ = 4 * (C + 1) * c ^ k := by ring
        _ ≤ 2 ^ 2 * 2 ^ C * 2 ^ (k * c) := by
            have : (4 : ℕ) ≤ 2 ^ 2 := by norm_num
            exact Nat.mul_le_mul (Nat.mul_le_mul this hC2) (hpow_ck.trans_eq hpow_ck')
    have hpow_sum : 2 ^ 2 * 2 ^ C * 2 ^ (k * c) = 2 ^ (2 + C + k * c) := by
      rw [pow_add, pow_add]
    have hexp_le : 2 + C + k * c ≤ (C + k + 3) * c := by
      have : 2 + C ≤ (C + 3) * c := by nlinarith
      nlinarith
    exact (hprod.trans_eq hpow_sum).trans (Nat.pow_le_pow_right (by omega) hexp_le)
  have hmul_le : (Nat.clog 2 (4 * (p.depth + 1)) + 1) * p.depth ≤
      (C * (C + k + 4)) * c ^ (k + 1) := by
    have h1 : Nat.clog 2 (4 * (p.depth + 1)) + 1 ≤ (C + k + 4) * c := by nlinarith
    have h2 : (Nat.clog 2 (4 * (p.depth + 1)) + 1) * p.depth ≤
        ((C + k + 4) * c) * (C * c ^ k) := Nat.mul_le_mul h1 hp_depth
    refine h2.trans_eq ?_
    rw [pow_succ]
    ring
  exact_mod_cast hmul_le

/-- `P^{EQcc} ⊆ coMA^{cc}`. -/
theorem classPEQcc_subset_classcoMAcc : ClassPEQcc ⊆ ClasscoMAcc :=
  classPEQcc_subset_classBPPcc.trans classBPPcc_subset_classcoMAcc

end Papers.lipics_itcs_2023_89

end
