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

public import «Papers».arxiv_2305_01354.ExtremePoints
public import «Papers».arxiv_2305_01354.Quotient

import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Reduction from Cocompact Nilpotent Group Actions to Free Lattice Actions

This module formalizes `\label{lemZd}` from Section 3.2 of Matti Richter, *Positive Harmonic
Functions on Graphs with Nilpotent Group Actions*, `arXiv:2305.01354v1`, under standard Lean
axioms.

## Main declarations

* `WeightedDigraph.multCharacterKer`, `WeightedDigraph.normal_multCharacterKer`: normal subgroup
  `R = ⋂_{f ∈ ℳ_ℝ} ker γ_f` of `G`.
* `WeightedDigraph.isSubgroupInvariant_multCharacterKer_of_mem_posHarmonicSetUnion`,
  `WeightedDigraph.stabilizer_le_multCharacterKer`,
  `WeightedDigraph.commutator_le_multCharacterKer`,
  `WeightedDigraph.mem_multCharacterKer_of_pow_mem`: `R`-invariance of `ℋ⁺_ℝ`, containment of all
  point stabilizers and `[G, G]`, and torsion-freeness of `G ⧸ R`.
* `WeightedDigraph.exists_normal_subgroup_quotient_zpow`: existence of a normal subgroup `R ≤ G`
  and rank `d : ℕ` with `G ⧸ R ≃* Multiplicative (Fin d → ℤ)` (`Lemma lemZd`).

## Source correspondence

* `\label{lemZd}` (`main.tex` lines 642–662): `WeightedDigraph.multCharacterKer`,
  `WeightedDigraph.exists_normal_subgroup_quotient_zpow`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology

section ReductionToFreeLattice

namespace WeightedDigraph

/-- Normal subgroup `R := ⋂_{f ∈ ℳ_ℝ} ker γ_f` of `G` defined as the intersection of the kernels
of all multiplicative characters associated to elements of `ℳ_ℝ` (`main.tex` line 648). -/
def multCharacterKer {X : Type*} (G : Type*) [Group G] [MulAction G X]
    (W : WeightedDigraph X) (x₀ : X) : Subgroup G :=
  ⨅ (f ∈ W.multNormPosHarmonicClosureUnion G x₀ Set.univ)
    (γ : G →* ℝ) (_ : IsMultiplicative (G := G) f γ), γ.ker

variable {G X : Type*} [Group G] [MulAction G X]

theorem mem_multCharacterKer_iff (W : WeightedDigraph X) (x₀ : X) {g : G} :
    g ∈ W.multCharacterKer G x₀ ↔
      ∀ f ∈ W.multNormPosHarmonicClosureUnion G x₀ Set.univ,
        ∀ (γ : G →* ℝ), IsMultiplicative (G := G) f γ → γ g = 1 := by
  simp [multCharacterKer, Subgroup.mem_iInf]

instance normal_multCharacterKer (W : WeightedDigraph X) (x₀ : X) :
    (W.multCharacterKer G x₀).Normal := by
  unfold multCharacterKer
  refine Subgroup.normal_iInf_normal fun f ↦ Subgroup.normal_iInf_normal fun _ ↦
    Subgroup.normal_iInf_normal fun γ ↦ Subgroup.normal_iInf_normal fun _ ↦ γ.normal_ker

/-- Every `f ∈ ℳ_ℝ` is `multCharacterKer`-invariant (`main.tex` line 649). -/
theorem isSubgroupInvariant_multCharacterKer_of_mem_multNormPosHarmonicClosureUnion
    (W : WeightedDigraph X) {x₀ : X} {f : X → ℝ}
    (hf : f ∈ W.multNormPosHarmonicClosureUnion G x₀ Set.univ) :
    IsSubgroupInvariant (W.multCharacterKer G x₀) f := by
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff G x₀ Set.univ).mp hf with ⟨l, -, hfl⟩
  rw [W.multNormPosHarmonicClosureLambda_def G,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hfl
  rcases hfl with ⟨_, γ, hγ⟩
  rw [isSubgroupInvariant_def]
  intro g hg
  have hginv : g⁻¹ ∈ W.multCharacterKer G x₀ := (W.multCharacterKer G x₀).inv_mem hg
  have hγ1 : γ g⁻¹ = 1 := (W.mem_multCharacterKer_iff x₀).mp hginv f hf γ hγ
  rw [((isMultiplicative_def f γ).mp hγ).2 g, hγ1, one_smul]

/-- Every `f ∈ ℋ⁺_ℝ` is `multCharacterKer`-invariant (`main.tex` line 649, via `CorChoq`). -/
theorem isSubgroupInvariant_multCharacterKer_of_mem_posHarmonicSetUnion [Countable X]
    [Group.IsNilpotent G] (W : WeightedDigraph X) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X)
    {f : X → ℝ} (hf : f ∈ W.posHarmonicSetUnion Set.univ) :
    IsSubgroupInvariant (W.multCharacterKer G x₀) f := by
  rcases (W.mem_posHarmonicSetUnion_iff Set.univ).mp hf with ⟨l, -, hfl⟩
  rw [W.posHarmonicSetLambda_def] at hfl
  have hconn_l : (W.subPotential l).IsConnected := (W.isConnected_subPotential l).mpr hconn
  have hG_l : (W.subPotential l).IsOpInvariant (⊤ : Subgroup G) := W.isOpInvariant_subPotential hG l
  obtain ⟨μ, hμ_prob, hμ_supp, -, hbary⟩ :=
    (W.subPotential l).choquet_posHarmonic_representation hconn_l hcocomp hG_l x₀ hfl
  let M_sub : Set ((W.subPotential l).normPosHarmonicClosure x₀) :=
    {k | k.1 ∈ (W.subPotential l).multNormPosHarmonicClosure G x₀}
  have hM_closed : IsClosed M_sub :=
    ((W.subPotential l).isClosed_multNormPosHarmonicClosure G hconn_l x₀).preimage
      continuous_subtype_val
  have hsupp_le : {k : (W.subPotential l).normPosHarmonicClosure x₀ |
      k.1 ∈ ((W.subPotential l).normPosHarmonicClosure x₀).extremePoints ℝ ∧
      k.1 ∈ (W.subPotential l).harmonicSet ∧ ∃ γ : G →* ℝ, IsMultiplicative k.1 γ} ⊆ M_sub :=
    fun k hk ↦ ((W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀).mpr ⟨k.2, hk.2.2⟩
  have hμ_M : μ M_sub = 1 :=
    le_antisymm prob_le_one (hμ_supp ▸ measure_mono hsupp_le)
  have hae : ∀ᵐ k ∂μ, k ∈ M_sub := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hM_closed.measurableSet).mpr hμ_M
  rw [isSubgroupInvariant_iff_forall_eval]
  intro r hr x
  rw [(hbary (r • x)).2, (hbary x).2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hae] with k hk
  have hk_union : k.1 ∈ W.multNormPosHarmonicClosureUnion G x₀ Set.univ := by
    rw [W.mem_multNormPosHarmonicClosureUnion_iff G x₀ Set.univ]
    refine ⟨l, trivial, ?_⟩
    rw [W.multNormPosHarmonicClosureLambda_def G]
    exact hk
  have hinv := W.isSubgroupInvariant_multCharacterKer_of_mem_multNormPosHarmonicClosureUnion
    hk_union
  exact (isSubgroupInvariant_iff_forall_eval _ k.1).mp hinv r hr x

/-- `multCharacterKer` contains all point stabilizers of the `G`-action (`main.tex` lines
649–650). -/
theorem stabilizer_le_multCharacterKer (W : WeightedDigraph X) (hconn : W.IsConnected)
    (x₀ x : X) :
    MulAction.stabilizer G x ≤ W.multCharacterKer G x₀ := by
  intro g hg
  rw [MulAction.mem_stabilizer_iff] at hg
  rw [W.mem_multCharacterKer_iff]
  intro f hf γ hγ
  rcases (W.mem_multNormPosHarmonicClosureUnion_iff G x₀ Set.univ).mp hf with ⟨l, -, hfl⟩
  rw [W.multNormPosHarmonicClosureLambda_def G,
    (W.subPotential l).mem_multNormPosHarmonicClosure_iff G x₀] at hfl
  have hconn_l : (W.subPotential l).IsConnected := (W.isConnected_subPotential l).mpr hconn
  have hs := ((W.subPotential l).mem_posSuperharmonicSetOne_iff x₀).mp
    ((W.subPotential l).normPosHarmonicClosure_subset_posSuperharmonicSetOne x₀ hfl.1)
  have hpos : 0 < f x := (W.subPotential l).pos_of_mem_posSuperharmonicSet hconn_l hs.1 x
  have hev := ((isMultiplicative_iff_eval f γ).mp hγ).2 g x
  rw [hg] at hev
  exact mul_right_cancel₀ hpos.ne' (hev.symm.trans (one_mul (f x)).symm)

/-- The commutator subgroup `[G, G]` is contained in `multCharacterKer` (`main.tex` line 652). -/
theorem commutator_le_multCharacterKer (W : WeightedDigraph X) (x₀ : X) :
    commutator G ≤ W.multCharacterKer G x₀ := by
  rw [_root_.commutator_def, Subgroup.commutator_def, Subgroup.closure_le]
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [SetLike.mem_coe, W.mem_multCharacterKer_iff]
  intro f _ γ hγ
  have hpos := (isMultiplicative_def f γ).mp hγ |>.1
  have ha_ne : γ a ≠ 0 := (hpos a).ne'
  have hb_ne : γ b ≠ 0 := (hpos b).ne'
  have hainv : γ a⁻¹ = (γ a)⁻¹ := by
    apply mul_left_cancel₀ ha_ne
    rw [← map_mul, mul_inv_cancel, map_one, mul_inv_cancel₀ ha_ne]
  have hbinv : γ b⁻¹ = (γ b)⁻¹ := by
    apply mul_left_cancel₀ hb_ne
    rw [← map_mul, mul_inv_cancel, map_one, mul_inv_cancel₀ hb_ne]
  rw [commutatorElement_def, map_mul, map_mul, map_mul, hainv, hbinv]
  field_simp [ha_ne, hb_ne]

private lemma eq_one_of_pos_pow_eq_one {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (hpow : r ^ n = 1) : r = 1 := by
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · exact absurd hpow (pow_lt_one₀ hr.le hlt hn.ne').ne
  · rfl
  · exact absurd hpow (one_lt_pow₀ hgt hn.ne').ne'

/-- Torsion-freeness of `G ⧸ multCharacterKer`: if `g ^ n ∈ multCharacterKer` with `0 < n`, then
`g ∈ multCharacterKer` (`main.tex` line 652). -/
theorem mem_multCharacterKer_of_pow_mem (W : WeightedDigraph X) {x₀ : X} {g : G} {n : ℕ}
    (hn : 0 < n) (hg : g ^ n ∈ W.multCharacterKer G x₀) :
    g ∈ W.multCharacterKer G x₀ := by
  rw [W.mem_multCharacterKer_iff] at hg ⊢
  intro f hf γ hγ
  have hpow : (γ g) ^ n = 1 := by
    rw [← map_pow]
    exact hg f hf γ hγ
  exact eq_one_of_pos_pow_eq_one ((isMultiplicative_def f γ).mp hγ |>.1 g) hn hpow

private noncomputable def quotientBasisEquiv {H : Type*} [Group H] (R : Subgroup H) [R.Normal]
    (hcomm : commutator H ≤ R)
    (htf : ∀ (q : H ⧸ R) (n : ℕ), 0 < n → q ^ n = 1 → q = 1)
    {S : Set (H ⧸ R)} (hS_fin : S.Finite) (hS_gen : Subgroup.closure S = ⊤) :
    Σ d : ℕ, (H ⧸ R) ≃* Multiplicative (Fin d → ℤ) := by
  classical
  let : CommGroup (H ⧸ R) :=
    { (inferInstance : Group (H ⧸ R)) with
      mul_comm := fun q₁ q₂ ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        apply eq_of_inv_mul_eq_one
        change (QuotientGroup.mk ((g₁ * g₂)⁻¹ * (g₂ * g₁)) : H ⧸ R) = 1
        rw [QuotientGroup.eq_one_iff]
        have hmem : g₂⁻¹ * g₁⁻¹ * g₂ * g₁ ∈ commutator H := by
          simpa [_root_.commutator_def, commutatorElement_def] using
            Subgroup.commutator_mem_commutator (Subgroup.mem_top g₂⁻¹) (Subgroup.mem_top g₁⁻¹)
        have hgrp : (g₁ * g₂)⁻¹ * (g₂ * g₁) = g₂⁻¹ * g₁⁻¹ * g₂ * g₁ := by
          simp [mul_assoc]
        rw [hgrp]
        exact hcomm hmem }
  have : Module.IsTorsionFree ℤ (Additive (H ⧸ R)) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m hrm ↦ ?_
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · right
      have hn : 0 < (-r).toNat := by omega
      have hcast : r = -((-r).toNat : ℤ) := by omega
      have hpow : (Additive.toMul m) ^ ((-r).toNat) = 1 := by
        have hz : (Additive.toMul m) ^ r = 1 := by
          simpa using congrArg Additive.toMul hrm
        rw [hcast, zpow_neg, zpow_natCast, inv_eq_one] at hz
        exact hz
      exact Additive.toMul.injective (htf (Additive.toMul m) (-r).toNat hn hpow)
    · exact Or.inl rfl
    · right
      have hn : 0 < r.toNat := by omega
      have hcast : r = (r.toNat : ℤ) := by omega
      have hpow : (Additive.toMul m) ^ r.toNat = 1 := by
        have hz : (Additive.toMul m) ^ r = 1 := by
          simpa using congrArg Additive.toMul hrm
        rwa [hcast, zpow_natCast] at hz
      exact Additive.toMul.injective (htf (Additive.toMul m) r.toNat hn hpow)
  let sFin : Finset (H ⧸ R) := hS_fin.toFinset
  let gen : sFin → Additive (H ⧸ R) := fun q ↦ Additive.ofMul q.1
  let N : Submodule ℤ (Additive (H ⧸ R)) := Submodule.span ℤ (Set.range gen)
  have hspan_top : N = ⊤ := by
    let K : Subgroup (H ⧸ R) :=
      { carrier := {q : H ⧸ R | Additive.ofMul q ∈ N}
        one_mem' := by
          change Additive.ofMul (1 : H ⧸ R) ∈ N
          rw [ofMul_one]
          exact N.zero_mem
        mul_mem' := fun {a b} (ha : Additive.ofMul a ∈ N) (hb : Additive.ofMul b ∈ N) ↦ by
          change Additive.ofMul (a * b) ∈ N
          rw [ofMul_mul]
          exact N.add_mem ha hb
        inv_mem' := fun {a} (ha : Additive.ofMul a ∈ N) ↦ by
          change Additive.ofMul a⁻¹ ∈ N
          rw [ofMul_inv]
          exact N.neg_mem ha }
    have hSK : S ⊆ (K : Set (H ⧸ R)) := by
      intro q hq
      exact Submodule.subset_span (R := ℤ) (M := Additive (H ⧸ R))
        ⟨⟨q, hS_fin.mem_toFinset.mpr hq⟩, rfl⟩
    have htop_le : (⊤ : Subgroup (H ⧸ R)) ≤ K := hS_gen ▸ (Subgroup.closure_le K).mpr hSK
    rw [eq_top_iff]
    intro m _
    exact htop_le (Subgroup.mem_top (Additive.toMul m))
  let bf := Module.basisOfFiniteTypeTorsionFree (R := ℤ) (M := Additive (H ⧸ R)) hspan_top
  refine ⟨bf.1, ?_⟩
  exact
    { toFun := fun q ↦ Multiplicative.ofAdd (bf.2.equivFun (Additive.ofMul q))
      invFun := fun z ↦ Additive.toMul (bf.2.equivFun.symm (Multiplicative.toAdd z))
      left_inv := fun q ↦ by
        dsimp only
        rw [toAdd_ofAdd, LinearEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun z ↦ by
        dsimp only
        rw [ofMul_toMul, LinearEquiv.apply_symm_apply, ofAdd_toAdd]
      map_mul' := fun q₁ q₂ ↦ by
        rw [ofMul_mul, map_add, ofAdd_add] }

/-- **`Lemma lemZd`** (`main.tex` lines 642–662): on a countable locally finite connected graph
`(b, c)` with a nilpotent cocompact group action `G` such that `H_{b, c}` is `G`-invariant, there
exists a normal subgroup `R` of `G` and `d : ℕ` such that every `f ∈ ℋ⁺_ℝ` is `R`-invariant, `R`
contains all point stabilizers of `G`, and `G ⧸ R ≃* Multiplicative (Fin d → ℤ)`. -/
theorem exists_normal_subgroup_quotient_zpow [Countable X] [Group.IsNilpotent G]
    (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) (hconn : W.IsConnected)
    (hcocomp : IsCocompactAction G X) (hG : W.IsOpInvariant (⊤ : Subgroup G)) (x₀ : X) :
    ∃ (R : Subgroup G) (_ : R.Normal) (d : ℕ),
      (∀ f ∈ W.posHarmonicSetUnion Set.univ, IsSubgroupInvariant R f) ∧
      (∀ x : X, MulAction.stabilizer G x ≤ R) ∧
      Nonempty ((G ⧸ R) ≃* Multiplicative (Fin d → ℤ)) := by
  classical
  let R : Subgroup G := W.multCharacterKer G x₀
  have hstab : ∀ x : X, MulAction.stabilizer G x ≤ R := W.stabilizer_le_multCharacterKer hconn x₀
  have hcomm_le : commutator G ≤ R := W.commutator_le_multCharacterKer x₀
  have htf_pow : ∀ (q : G ⧸ R) (n : ℕ), 0 < n → q ^ n = 1 → q = 1 := by
    intro q n hn hqn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change QuotientGroup.mk (g ^ n) = (1 : G ⧸ R) at hqn
    rw [QuotientGroup.eq_one_iff] at hqn ⊢
    exact W.mem_multCharacterKer_of_pow_mem hn hqn
  let W' : WeightedDigraph X := W.offDiag
  have hLF' : W'.IsLocallyFinite := W.isLocallyFinite_offDiag hLF
  have hconn' : W'.IsConnected := W.isConnected_offDiag.mpr hconn
  have hW'_inv : W'.IsGraphInvariant (⊤ : Subgroup G) :=
    (W.isOpInvariant_offDiag_iff (⊤ : Subgroup G)).mp hG
  obtain ⟨V, hV, hx₀V⟩ := exists_isFundamentalDomain_mem hcocomp x₀
  have hV_fin : V.Finite := (isFundamentalDomain_def.mp hV).1
  let cosetSet : X → X → Set (G ⧸ R) :=
    fun w y ↦ {q : G ⧸ R | ∃ s : G, QuotientGroup.mk s = q ∧ s • w = y}
  have hcoset_sub : ∀ w y : X, (cosetSet w y).Subsingleton := by
    rintro w y q₁ ⟨s₁, rfl, hs₁⟩ q₂ ⟨s₂, rfl, hs₂⟩
    have hsw : (s₁⁻¹ * s₂) • w = w := by rw [mul_smul, hs₂, ← hs₁, inv_smul_smul]
    have hmemR : s₁⁻¹ * s₂ ∈ R := hstab w (MulAction.mem_stabilizer_iff.mpr hsw)
    exact QuotientGroup.eq.mpr hmemR
  let S : Set (G ⧸ R) :=
    ⋃ v ∈ V, ⋃ y ∈ {y : X | 0 < W'.b v y}, ⋃ w ∈ V, cosetSet w y
  have hS_fin : S.Finite :=
    hV_fin.biUnion fun v _ ↦ ((W'.isLocallyFinite_def.mp hLF') v).biUnion fun y _ ↦
      hV_fin.biUnion fun w _ ↦ (hcoset_sub w y).finite
  have hS_gen : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨n, p, hp0, hpn, hstep⟩ :=
      (W'.isConnected_iff_exists_fin_path.mp hconn') x₀ (g • x₀)
    choose g_rep v_rep hv_rep hg_rep using fun k : Fin (n + 1) ↦ hV.exists_smul_eq (p k)
    have hmk_mem : ∀ k : Fin (n + 1),
        (QuotientGroup.mk (g_rep k) : G ⧸ R) ∈ Subgroup.closure S := by
      intro k
      induction k using Fin.induction with
      | zero =>
        have heq0 : g_rep 0 • v_rep 0 = (1 : G) • x₀ := by rw [hg_rep 0, hp0, one_smul]
        have hv0 : v_rep 0 = x₀ := hV.eq_of_smul_eq (hv_rep 0) hx₀V heq0
        rw [hv0, one_smul] at heq0
        have hmem0 : g_rep 0 ∈ R := hstab x₀ (MulAction.mem_stabilizer_iff.mpr heq0)
        have hq0 : (QuotientGroup.mk (g_rep 0) : G ⧸ R) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem0
        rw [hq0]
        exact Subgroup.one_mem _
      | succ i ih =>
        let s : G := (g_rep i.castSucc)⁻¹ * g_rep i.succ
        have hb_pos : 0 < W'.b (v_rep i.castSucc) (s • v_rep i.succ) := by
          have hstep_i := hstep i
          rw [← hg_rep i.castSucc, ← hg_rep i.succ] at hstep_i
          have hinv_b := ((W'.isGraphInvariant_def ⊤).mp hW'_inv
            (g_rep i.castSucc)⁻¹ (Subgroup.mem_top _)
            (g_rep i.castSucc • v_rep i.castSucc) (g_rep i.succ • v_rep i.succ)).1
          rw [← hinv_b, inv_smul_smul, ← mul_smul] at hstep_i
          exact hstep_i
        have hs_mem : (QuotientGroup.mk s : G ⧸ R) ∈ S := by
          refine Set.mem_biUnion (hv_rep i.castSucc) <|
            Set.mem_biUnion hb_pos <| Set.mem_biUnion (hv_rep i.succ) ⟨s, rfl, rfl⟩
        have hmul : g_rep i.succ = g_rep i.castSucc * s := by simp [s]
        rw [hmul, QuotientGroup.mk_mul]
        exact Subgroup.mul_mem _ ih (Subgroup.subset_closure hs_mem)
    have heqn : g_rep (Fin.last n) • v_rep (Fin.last n) = g • x₀ := by
      rw [hg_rep (Fin.last n), hpn]
    have hvn : v_rep (Fin.last n) = x₀ := hV.eq_of_smul_eq (hv_rep (Fin.last n)) hx₀V heqn
    rw [hvn] at heqn
    have hstab_n : (g_rep (Fin.last n))⁻¹ * g ∈ R := by
      refine hstab x₀ (MulAction.mem_stabilizer_iff.mpr ?_)
      rw [mul_smul, ← heqn, inv_smul_smul]
    have hmk_eq : (QuotientGroup.mk g : G ⧸ R) = QuotientGroup.mk (g_rep (Fin.last n)) :=
      (QuotientGroup.eq.mpr hstab_n).symm
    rw [hmk_eq]
    exact hmk_mem (Fin.last n)
  let eqv := quotientBasisEquiv R hcomm_le htf_pow hS_fin hS_gen
  exact ⟨R, inferInstance, eqv.1,
    fun f hf ↦ W.isSubgroupInvariant_multCharacterKer_of_mem_posHarmonicSetUnion
      hconn hcocomp hG x₀ hf,
    hstab, ⟨eqv.2⟩⟩

end WeightedDigraph

end ReductionToFreeLattice

end Papers.arxiv_2305_01354
