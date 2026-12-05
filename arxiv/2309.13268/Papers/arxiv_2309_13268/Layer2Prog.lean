module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.Layer2Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Layer 2 Exact Quantum Search (`layer2FiberProg`) and Layer-1 Sub-Checker `B̄₁`

This module instantiates Layer 2 (`main.tex:730-746`) and the Layer-1 auxiliary bit-flip checker
`B̄₁` (`\bar{C}_1`, `main.tex:780-787`) of Guanzhong Li and Lvzhou Li, *Derandomization of quantum
algorithm for triangle finding* (`arXiv:2309.13268`) on top of `Layer2Walk.lean`:

* **Layer-2 phase oracle (`l2OracleProg`)**: controls `layer2PhaseOracleFiberBox` over `L2State`
  (`(4 * k₃ + 2) * q₄` queries, always even), acting on `l2FiberEmbed` identically to
  `markedPhaseShift (l2MarkedSubspace (n - r₁) r₂ K) θ` on marked `R₁` and as the identity on
  unmarked `R₁`.
* **Layer-2 exact search (`layer2FiberProg`)**: starts directly from Layer 1's data state
  `l2FiberInitState` (`|D(R₁)⟩`) with **0 setup queries**, runs `l2IterCount (n - r₁) r₂`
  alternating rounds of `2 * vwEedpT r₂` walk steps and `l2OracleProg` checks (`O(n^(7.5/7))`
  queries), landing with exact probability `1` on class `|1, 0⟩` (`|R₂ ∩ Δ| = 1 ∧ y ∉ Δ`) when
  `|R₁ ∩ Δ| = 1`.
* **Layer-1 sub-checker (`layer1BarCheckFiber`)**: exact uncomputation `A₂† ∘ O₂(π) ∘ A₂` converted
  via `QProg.phaseToBitFlip` into a clean bit-flip on `Bool` (`2 * q(A₂) + q(O₂)` queries) that
  flips `b₁` iff `|R₁ ∩ Δ| = 1` and restores `|D(R₁)⟩` and all Layer-2/3/4 ancillas.
-/

public section

namespace Papers.arxiv_2309_13268

open Finset Cslib.Quantum
open scoped InnerProductSpace BigOperators

/-! ### 1. Layer-2 Phase Oracle and Exact Search Program (`layer2FiberProg`) -/

/-- Lift a Layer-2 state `st` on a fixed `R₁` to a Layer-3 control fiber `L3Ctrl`. -/
@[expose] def l2ToL3Ctrl {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) : L3Ctrl n M r₁ r₂ :=
  ⟨R₁, st.R₂, st.G₁₂, l2YVertex hn R₁ ⟨st.R₂, st.yIdx⟩⟩

theorem l2ToL3Ctrl_R₁ {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) : (l2ToL3Ctrl hn R₁ st).R₁ = R₁ := rfl

theorem l2ToL3Ctrl_R₂ {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) : (l2ToL3Ctrl hn R₁ st).R₂ = st.R₂ := rfl

theorem l2ToL3Ctrl_G₁₂ {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) : (l2ToL3Ctrl hn R₁ st).G₁₂ = st.G₁₂ := rfl

theorem l2ToL3Ctrl_y {n M r₁ r₂ : ℕ} (hn : 0 < n) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) : (l2ToL3Ctrl hn R₁ st).y = l2YVertex hn R₁ ⟨st.R₂, st.yIdx⟩ := rfl

/-- Layer-2 checking phase oracle `O₂(θ)` on `L2FiberWork`, controlling `layer2PhaseOracleFiberBox`
over `L2State` (`(4 * k₃ + 2) * q₄` queries, always even). -/
noncomputable def l2OracleProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (R₁ : SubsetCard n r₁) (θ : ℝ) :
    QProg (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  let qO₂ := (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))
  (QProg.controlled qO₂
    (fun st : L2State n M r₁ r₂ ↦
      layer2PhaseOracleFiberBox (m := m) hn hr₁ hr₂ hN₃ d (l2ToL3Ctrl hn R₁ st) θ)
    (fun st ↦ by simp [qO₂])).reindexWork (L2FiberWork.equivL3State n M r₁ r₂ m).symm

@[simp] theorem queries_l2OracleProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (R₁ : SubsetCard n r₁) (θ : ℝ) :
    (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ θ).queries =
      (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [l2OracleProg]

/-- Concrete Layer-2 exact search program `layer2FiberProg` on `L2FiberWork`:
`0` setup queries (`l2PrepUnitary`) followed by `k₂ = l2IterCount (n - r₁) r₂` alternating rounds
of `(W₂^{t₂} ∘ O₂(α₁)) ∘ (W₂^{t₂} ∘ O₂(α₂))`, using `k₂ * (4 * r₁ * t₂ + 2 * q(O₂))` queries. -/
noncomputable def layer2FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (R₁ : SubsetCard n r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  let t₂ := vwEedpT r₂
  let θ₁ := vwEedpTheta1 (n - r₁) r₂
  let θ₂ := vwEedpTheta2 (n - r₁) r₂
  let α := l2Angles (n - r₁) r₂
  let U_walk := (l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t₂
  let round1 := U_walk.comp (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ α.1)
  let round2 := U_walk.comp (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ α.2)
  let body := (round1.comp round2).pow (l2IterCount (n - r₁) r₂)
  body.comp (QProg.ofUnitary (l2PrepUnitary hN₂))

@[simp] theorem queries_layer2FiberProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    (layer2FiberProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).queries =
      l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)))) := by
  simp only [layer2FiberProg, QProg.queries_comp, QProg.queries_pow, QProg.queries_ofUnitary,
    queries_l2WalkStepProg, queries_l2OracleProg]
  ring

private theorem eval_l2OracleProg_ket {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M) (R₁ : SubsetCard n r₁)
    (st : L2State n M r₁ r₂) (θ : ℝ) (ω : ℂ)
    (hfib : (layer2PhaseOracleFiberBox (m := m) hn hr₁ hr₂ hN₃ d (l2ToL3Ctrl hn R₁ st) θ).eval
        (weightOracleStep M) G.weight (l3InitKetBox hn hr₁ hr₂ hN₃) =
      ω • l3InitKetBox hn hr₁ hr₂ hN₃) :
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
    (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ θ).eval (weightOracleStep M) G.weight
        (ket (zeroIdx, (0 : WeightBits M), ⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩)) =
      ω • ket (zeroIdx, (0 : WeightBits M), ⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩) := by
  intro zeroIdx l3₀
  let e := (L2FiberWork.equivL3State n M r₁ r₂ m).symm
  let iso : ValueState (Fin n × Fin n) (WeightBits M)
        (L3WorkBox n M r₁ r₂ m × L2State n M r₁ r₂) ≃ₗᵢ[ℂ]
      ValueState (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (Equiv.prodCongr (.refl _) (Equiv.prodCongr (.refl _) e))
  have hiso_ket : iso (ket (zeroIdx, (0 : WeightBits M), (l3₀, st))) =
      ket (zeroIdx, (0 : WeightBits M), ⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩) := by
    ext ⟨i, v, w⟩
    change (ket (zeroIdx, (0 : WeightBits M), (l3₀, st))).ofLp (i, v, e.symm w) = _
    simp only [ket_apply, Prod.mk.injEq]
    refine if_congr ?_ rfl rfl
    rcases w with ⟨r2', y', g', yc', l3'⟩
    rcases st with ⟨r2, y, g, yc⟩
    simp only [e, Equiv.symm_symm, L2FiberWork.equivL3State_apply, Prod.mk.injEq,
      L2State.mk.injEq, L2FiberWork.mk.injEq]
    tauto
  rw [← hiso_ket, l2OracleProg, QProg.eval_reindexWork]
  change iso ((QProg.controlled _ _ _).eval (weightOracleStep M) G.weight (iso.symm (iso _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, ← map_smul, QProg.eval_controlled]
  congr 1
  ext ⟨i, v, l3, st'⟩
  rw [fiberUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hst : st' = st
  · subst hst
    have hslice : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L3WorkBox n M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M), (l3₀, st'))).ofLp (p.1, p.2.1, p.2.2, st')) =
        l3InitKetBox hn hr₁ hr₂ hN₃ := by
      rw [l3InitKetBox_eq_ket]; ext ⟨a, b, c⟩; simp [ket_apply, zeroIdx, l3₀]
    rw [hslice, hfib, l3InitKetBox_eq_ket]; simp [ket_apply, zeroIdx, l3₀]
  · have hzero : (WithLp.toLp 2 fun p : (Fin n × Fin n) × WeightBits M × L3WorkBox n M r₁ r₂ m ↦
        (ket (zeroIdx, (0 : WeightBits M), (l3₀, st))).ofLp (p.1, p.2.1, p.2.2, st')) = 0 := by
      ext ⟨a, b, c⟩; simp [ket_apply, hst]
    rw [hzero, map_zero]; simp [ket_apply, hst]

/-- Markedness bridge: if `G` has unique target triangle `Δ` with `|R₁ ∩ Δ| = 1`, let `K` be the
2-element pull-back of `Δ \ R₁` along `l2CompEmb R₁`. Then `l2OracleProg θ` acts on
`l2FiberEmbed φ` identically to `markedPhaseShift (l2MarkedSubspace (n - r₁) r₂ K) θ`. -/
private theorem eval_l2OracleProg_marked_embed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ)
    (R₁ : SubsetCard n r₁) (hR₁_hit : (R₁.val ∩ Δ).card = 1) (θ : ℝ)
    (φ : VertexWalkSpace (n - r₁) r₂) :
    let K : Finset (Fin (n - r₁)) := Finset.univ.filter fun j ↦ l2CompEmb R₁ j ∈ Δ
    (l2OracleProg (m := m) hn (by omega) (by omega) hN₃ d R₁ θ).eval (weightOracleStep M) G.weight
        (l2FiberEmbed hn (by omega) (by omega) hN₃ G R₁ φ) =
      l2FiberEmbed hn (by omega) (by omega) hN₃ G R₁
        (markedPhaseShift (l2MarkedSubspace (n - r₁) r₂ K) θ φ) := by
  intro K
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  have hK_map : K.map (l2CompEmb R₁).toEmbedding = Δ \ R₁.val := by
    ext v; simp only [Finset.mem_map, K, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, l2CompEmb_notMem R₁ j⟩
    · rintro ⟨hvΔ, hvR₁⟩
      have hv_comp : v ∈ Finset.univ \ R₁.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvR₁⟩
      set hcomp : (Finset.univ \ R₁.val).card = n - r₁ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
      refine ⟨((Finset.univ \ R₁.val).orderIsoOfFin hcomp).symm ⟨v, hv_comp⟩, ?_, ?_⟩
      · have heq : l2CompEmb R₁ (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).symm ⟨v, hv_comp⟩) =
            v := congrArg Subtype.val (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).apply_symm_apply
              ⟨v, hv_comp⟩)
        rwa [heq]
      · exact congrArg Subtype.val (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).apply_symm_apply
          ⟨v, hv_comp⟩)
  have hK_card : K.card = 2 := by
    have h1 := congrArg Finset.card hK_map
    rw [Finset.card_map, Finset.card_sdiff, hR₁_hit, hΔ.1] at h1
    omega
  have hbasis : ∀ s : VertexWalkState (n - r₁) r₂,
      (l2OracleProg (m := m) hn hr₁' hr₂' hN₃ d R₁ θ).eval (weightOracleStep M) G.weight
          (l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ (vwKet s)) =
        l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁
          (markedPhaseShift (l2MarkedSubspace (n - r₁) r₂ K) θ (vwKet s)) := by
    intro s
    let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁' hr₂' hN₃
    set p := l2PosInj R₁ s
    set st : L2State n M r₁ r₂ := ⟨p.R₂, p.yIdx, dataMatrix G R₁ p.R₂, 0⟩
    set c₃ := l2ToL3Ctrl hn R₁ st
    have hdisj : Disjoint R₁.val p.R₂.val := by
      rw [l2PosInj_R₂_val]; exact (l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩).symm
    have hy_eq : l2YVertex hn R₁ p = l2CompEmb R₁ s.1.2 := l2YVertex_l2PosInj hn R₁ s
    have hval : L3FiberValid G c₃ := by
      refine ⟨hdisj, ?_, ?_, rfl⟩
      · dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]; exact l2CompEmb_notMem R₁ s.1.2
      · dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]
        intro hv; rw [l2PosInj_R₂_val] at hv
        obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hv
        exact s.2.2 ((l2CompEmb R₁).injective hEq ▸ hj)
    have hE_ket : l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ (vwKet s) =
        ket (zeroIdx, (0 : WeightBits M), ⟨st.R₂, st.yIdx, st.G₁₂, st.yCol, l3₀⟩) :=
      l2FiberEmbed_vwKet hn hr₁' hr₂' hN₃ G R₁ s
    by_cases hcls : s ∈ vertexWalkClass (n - r₁) r₂ K 2
    · have hmem_sub : vwKet s ∈ l2MarkedSubspace (n - r₁) r₂ K :=
        vwKet_mem_l2MarkedSubspace hcls
      rw [markedPhaseShift_of_mem _ hmem_sub, map_smul, hE_ket]
      have hSK : (s.1.1 ∩ K).card = 1 ∧ s.1.2 ∉ K := by
        have hm := mem_vertexWalkClass.mp hcls
        refine ⟨hm.1, fun hyK ↦ ?_⟩
        have h1 : ({s.1.2} ∩ K).card = 1 := by
          have : ({s.1.2} ∩ K : Finset (Fin (n - r₁))) = {s.1.2} := by ext x; simp [hyK]
          rw [this, Finset.card_singleton]
        have h0 : ({s.1.2} ∩ K).card = 0 := hm.2
        omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hR₁_hit
      obtain ⟨j₂, hj₂⟩ := Finset.card_eq_one.mp hSK.1
      have hu₁_mem : u₁ ∈ R₁.val ∧ u₁ ∈ Δ := Finset.mem_inter.mp (hu₁ ▸ Finset.mem_singleton_self _)
      have hj₂_mem : j₂ ∈ s.1.1 ∧ j₂ ∈ K := Finset.mem_inter.mp (hj₂ ▸ Finset.mem_singleton_self _)
      have hK_two : (K.erase j₂).card = 1 := by
        rw [Finset.card_erase_of_mem hj₂_mem.2, hK_card]
      obtain ⟨j₃, hj₃⟩ := Finset.card_eq_one.mp hK_two
      have hj₃_mem : j₃ ∈ K.erase j₂ := hj₃ ▸ Finset.mem_singleton_self _
      have hj₃_ne : j₃ ≠ j₂ := (Finset.mem_erase.mp hj₃_mem).1
      have hj₃_K : j₃ ∈ K := (Finset.mem_erase.mp hj₃_mem).2
      have hj₃_notS : j₃ ∉ s.1.1 := fun h ↦ by
        have : j₃ ∈ s.1.1 ∩ K := Finset.mem_inter.mpr ⟨h, hj₃_K⟩
        rw [hj₂, Finset.mem_singleton] at this; exact hj₃_ne this
      have hj₃_ney : j₃ ≠ s.1.2 := fun h ↦ hSK.2 (h ▸ hj₃_K)
      set u₂ := l2CompEmb R₁ j₂
      set u₃ := l2CompEmb R₁ j₃
      have hu₂_R₂ : u₂ ∈ p.R₂.val := by
        rw [l2PosInj_R₂_val]; exact Finset.mem_map.mpr ⟨j₂, hj₂_mem.1, rfl⟩
      have hu₂_Δ : u₂ ∈ Δ := (Finset.mem_filter.mp hj₂_mem.2).2
      have hu₃_Δ : u₃ ∈ Δ := (Finset.mem_filter.mp hj₃_K).2
      have hu₃_notR₁ : u₃ ∉ R₁.val := l2CompEmb_notMem R₁ j₃
      have hu₃_notR₂ : u₃ ∉ p.R₂.val := fun h ↦ by
        rw [l2PosInj_R₂_val] at h
        obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp h
        exact hj₃_notS ((l2CompEmb R₁).injective hEq ▸ hj)
      have hu₃_ney : u₃ ≠ c₃.y := by
        dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]
        intro hEq; exact hj₃_ney ((l2CompEmb R₁).injective hEq)
      have hΔ_eq : ({u₁, u₂, u₃} : Finset (Fin n)) = Δ := by
        have h12 : u₁ ≠ u₂ := fun h ↦
          l2CompEmb_notMem R₁ j₂ (by change u₂ ∈ R₁.val; rw [← h]; exact hu₁_mem.1)
        have h13 : u₁ ≠ u₃ := fun h ↦ hu₃_notR₁ (h ▸ hu₁_mem.1)
        have h23 : u₂ ≠ u₃ := fun h ↦ hj₃_ne ((l2CompEmb R₁).injective h).symm
        have hsub : ({u₁, u₂, u₃} : Finset (Fin n)) ⊆ Δ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hu₁_mem.2
          · exact hu₂_Δ
          · exact hu₃_Δ
        have hcard3 : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hΔ.1, hcard3])
      obtain ⟨idx₀, hidx₀_eq⟩ := l3Vertex_surjective hn hval hu₃_notR₁ hu₃_notR₂ hu₃_ney
      set i₁ := subsetIdx R₁ u₁ hu₁_mem.1
      set i₂ := subsetIdx p.R₂ u₂ hu₂_R₂
      have hL3uniq : L3FiberUniqueMarked hn G d c₃ idx₀ := by
        refine ⟨⟨i₁, i₂, fun a₁ a₂ ↦ ?_⟩, fun idx hidx a₁ a₂ htri ↦ ?_⟩
        · constructor
          · intro htri
            have hTΔ := huniq.unique htri hΔ
            have ha₁_mem : R₁.val.orderEmbOfFin R₁.prop a₁ ∈ R₁.val ∩ Δ :=
              Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem R₁.val R₁.prop a₁,
                hTΔ ▸ Finset.mem_insert_self _ _⟩
            rw [hu₁, Finset.mem_singleton] at ha₁_mem
            have ha₂_mem : p.R₂.val.orderEmbOfFin p.R₂.prop a₂ ∈ p.R₂.val :=
              Finset.orderEmbOfFin_mem p.R₂.val p.R₂.prop a₂
            have ha₂_Δ : p.R₂.val.orderEmbOfFin p.R₂.prop a₂ ∈ Δ :=
              hTΔ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have ha₂_map : p.R₂.val.orderEmbOfFin p.R₂.prop a₂ ∈
                s.1.1.map (l2CompEmb R₁).toEmbedding := l2PosInj_R₂_val R₁ s ▸ ha₂_mem
            obtain ⟨j', hj'S, hj'Eq⟩ := Finset.mem_map.mp ha₂_map
            have hj'_in : j' ∈ s.1.1 ∩ K :=
              Finset.mem_inter.mpr ⟨hj'S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'Eq ▸ ha₂_Δ⟩⟩
            rw [hj₂, Finset.mem_singleton] at hj'_in
            have ha₂_eq : p.R₂.val.orderEmbOfFin p.R₂.prop a₂ = u₂ := by
              rw [← hj'Eq, hj'_in]; rfl
            exact ⟨(R₁.val.orderEmbOfFin R₁.prop).injective
                (ha₁_mem.trans (orderEmb_subsetIdx R₁ hu₁_mem.1).symm),
              (p.R₂.val.orderEmbOfFin p.R₂.prop).injective
                (ha₂_eq.trans (orderEmb_subsetIdx p.R₂ hu₂_R₂).symm)⟩
          · rintro ⟨rfl, rfl⟩
            change IsTargetTriangle G d
              {R₁.val.orderEmbOfFin R₁.prop i₁, p.R₂.val.orderEmbOfFin p.R₂.prop i₂,
                l3Vertex hn c₃ idx₀}
            rw [orderEmb_subsetIdx R₁ hu₁_mem.1, orderEmb_subsetIdx p.R₂ hu₂_R₂, hidx₀_eq, hΔ_eq]
            exact hΔ
        · have hTΔ := huniq.unique htri hΔ
          have hz_Δ : l3Vertex hn c₃ idx ∈ Δ := by
            rw [← hTΔ, l3ToL4Ctrl_z]; simp
          have hz_val := l3ToL4Ctrl_valid hn hval idx
          have hz_ne_u₁ : l3Vertex hn c₃ idx ≠ u₁ := fun h ↦
            hz_val.1.2.1 (by change l3Vertex hn c₃ idx ∈ R₁.val; rw [h]; exact hu₁_mem.1)
          have hz_ne_u₂ : l3Vertex hn c₃ idx ≠ u₂ := fun h ↦
            hz_val.1.2.2.1 (by change l3Vertex hn c₃ idx ∈ p.R₂.val; rw [h]; exact hu₂_R₂)
          rw [← hΔ_eq] at hz_Δ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_Δ
          have hz_eq_u₃ : l3Vertex hn c₃ idx = u₃ := by
            rcases hz_Δ with h | h | h
            · exact absurd h hz_ne_u₁
            · exact absurd h hz_ne_u₂
            · exact h
          exact hidx (l3Vertex_injective hn hval (hz_eq_u₃.trans hidx₀_eq.symm))
      exact eval_l2OracleProg_ket hn hr₁' hr₂' hN₃ G d R₁ st θ _
        (eval_layer2PhaseOracleFiberBox_marked hn hm hr₁ hr₂ hN₃ hsmall G d hval hL3uniq θ)
    · have horth_sub : vwKet s ∈ (l2MarkedSubspace (n - r₁) r₂ K)ᗮ :=
        vwKet_mem_orthogonal_l2MarkedSubspace hcls
      rw [markedPhaseShift_of_mem_orthogonal _ horth_sub, hE_ket]
      have hL3unm : L3FiberUnmarked hn G d c₃ := by
        intro idx a₁ a₂ htri
        have hTΔ := huniq.unique htri hΔ
        have hz_val := l3ToL4Ctrl_valid hn hval idx
        set a := R₁.val.orderEmbOfFin R₁.prop a₁
        set b := p.R₂.val.orderEmbOfFin p.R₂.prop a₂
        set z := l3Vertex hn c₃ idx
        have ha_R₁ : a ∈ R₁.val := Finset.orderEmbOfFin_mem R₁.val R₁.prop a₁
        have hb_R₂ : b ∈ p.R₂.val := Finset.orderEmbOfFin_mem p.R₂.val p.R₂.prop a₂
        have hz_notR₂ : z ∉ p.R₂.val := hz_val.1.2.2.1
        have hz_ney : z ≠ c₃.y := hz_val.2
        have hR₂_inter : p.R₂.val ∩ Δ = {b} := by
          ext v; rw [← hTΔ, Finset.mem_inter, Finset.mem_insert, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_singleton]
          constructor
          · rintro ⟨hvR₂, rfl | rfl | rfl⟩
            · exact absurd hvR₂ (Finset.disjoint_left.mp hdisj ha_R₁)
            · rfl
            · exact absurd hvR₂ hz_notR₂
          · rintro rfl; exact ⟨hb_R₂, Or.inr (Or.inl rfl)⟩
        have hy_notΔ : c₃.y ∉ Δ := by
          rw [← hTΔ]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hval.2.1 (h ▸ ha_R₁), fun h ↦ hval.2.2.1 (h ▸ hb_R₂), hz_ney.symm⟩
        apply hcls
        rw [mem_vertexWalkClass]
        have hmap_inter : (s.1.1 ∩ K).map (l2CompEmb R₁).toEmbedding = p.R₂.val ∩ Δ := by
          have hpR₂ : p.R₂.val = s.1.1.map (l2CompEmb R₁).toEmbedding := l2PosInj_R₂_val R₁ s
          rw [hpR₂]
          ext v; simp only [Finset.mem_map, Finset.mem_inter, K, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, ⟨hjS, hjΔ⟩, rfl⟩
            exact ⟨⟨j, hjS, rfl⟩, hjΔ⟩
          · rintro ⟨⟨j, hjS, rfl⟩, hvΔ⟩
            exact ⟨j, ⟨hjS, hvΔ⟩, rfl⟩
        have hcard1 : (s.1.1 ∩ K).card = 1 := by
          have := congrArg Finset.card hmap_inter
          rw [Finset.card_map, hR₂_inter, Finset.card_singleton] at this; exact this
        have hy_notK : s.1.2 ∉ K := fun hyK ↦ hy_notΔ (by
          have hy_in := (Finset.mem_filter.mp hyK).2
          dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]; exact hy_in)
        refine ⟨hcard1, ?_⟩
        have hemp : ({s.1.2} ∩ K : Finset (Fin (n - r₁))) = ∅ := by ext x; simp [hy_notK]
        rw [hemp, Finset.card_empty]; rfl
      have h1 := eval_l2OracleProg_ket hn hr₁' hr₂' hN₃ G d R₁ st θ 1 (by
        rw [one_smul]
        exact eval_layer2PhaseOracleFiberBox_unmarked hn hr₁' hr₂' hN₃ G d hval hL3unm θ)
      dsimp only at h1; rwa [one_smul] at h1
  have hφ_sum : φ = ∑ s : VertexWalkState (n - r₁) r₂, φ s • vwKet s := by
    ext s; rw [eucl_sum_apply, Finset.sum_eq_single s]
    · simp [vwKet_apply]
    · intro s' _ hs'; simp [vwKet_apply, hs'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hφ_sum, map_sum, map_sum]
  conv_rhs => rw [hφ_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, hbasis s]

/-- Unmarkedness bridge: if NO target triangle intersects `R₁` in exactly 1 vertex, then
`l2OracleProg θ` acts as the identity on all of `range (l2FiberEmbed hn ... G R₁)`. -/
private theorem eval_l2OracleProg_unmarked_embed {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (G : WeightedGraph n M) (d : Fin M)
    (R₁ : SubsetCard n r₁) (hno : ∀ Δ : Finset (Fin n), IsTargetTriangle G d Δ →
      (R₁.val ∩ Δ).card ≠ 1) (θ : ℝ) (φ : VertexWalkSpace (n - r₁) r₂) :
    (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ θ).eval (weightOracleStep M) G.weight
        (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ φ) =
      l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ φ := by
  let zeroIdx : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let l3₀ := l3DefaultWorkBox (n := n) (M := M) hr₁ hr₂ hN₃
  rw [l2FiberEmbed_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul]
  congr 1
  set p := l2PosInj R₁ s
  set st : L2State n M r₁ r₂ := ⟨p.R₂, p.yIdx, dataMatrix G R₁ p.R₂, 0⟩
  set c₃ := l2ToL3Ctrl hn R₁ st
  have hdisj : Disjoint R₁.val p.R₂.val := by
    rw [l2PosInj_R₂_val]; exact (l2MapSubset_disjoint R₁ ⟨s.1.1, s.2.1⟩).symm
  have hy_eq : l2YVertex hn R₁ p = l2CompEmb R₁ s.1.2 := l2YVertex_l2PosInj hn R₁ s
  have hval : L3FiberValid G c₃ := by
    refine ⟨hdisj, ?_, ?_, rfl⟩
    · dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]; exact l2CompEmb_notMem R₁ s.1.2
    · dsimp only [c₃, l2ToL3Ctrl, st]; rw [hy_eq]
      intro hv; rw [l2PosInj_R₂_val] at hv
      obtain ⟨j, hj, hEq⟩ := Finset.mem_map.mp hv
      exact s.2.2 ((l2CompEmb R₁).injective hEq ▸ hj)
  have hL3unm : L3FiberUnmarked hn G d c₃ := by
    intro idx a₁ a₂ htri
    have hz_val := l3ToL4Ctrl_valid hn hval idx
    set a := R₁.val.orderEmbOfFin R₁.prop a₁
    set b := p.R₂.val.orderEmbOfFin p.R₂.prop a₂
    set z := l3Vertex hn c₃ idx
    have ha_R₁ : a ∈ R₁.val := Finset.orderEmbOfFin_mem R₁.val R₁.prop a₁
    have hb_notR₁ : b ∉ R₁.val :=
      Finset.disjoint_left.mp hdisj.symm (Finset.orderEmbOfFin_mem p.R₂.val p.R₂.prop a₂)
    have hz_notR₁ : z ∉ R₁.val := hz_val.1.2.1
    have hcard1 : (R₁.val ∩ ({a, b, z} : Finset (Fin n))).card = 1 := by
      have hEq : R₁.val ∩ ({a, b, z} : Finset (Fin n)) = {a} := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hvR₁, rfl | rfl | rfl⟩
          · rfl
          · exact absurd hvR₁ hb_notR₁
          · exact absurd hvR₁ hz_notR₁
        · rintro rfl; exact ⟨ha_R₁, Or.inl rfl⟩
      rw [hEq, Finset.card_singleton]
    exact hno _ htri hcard1
  have h1 := eval_l2OracleProg_ket hn hr₁ hr₂ hN₃ G d R₁ st θ 1 (by
    rw [one_smul]
    exact eval_layer2PhaseOracleFiberBox_unmarked hn hr₁ hr₂ hN₃ G d hval hL3unm θ)
  dsimp only at h1; rwa [one_smul] at h1

/-- **Layer-2 Exactness on Marked `R₁` (`|R₁ ∩ Δ| = 1`)**: `layer2FiberProg` maps
`l2FiberInitState` with norm `1` onto `ℂ ∙ l2FiberEmbed (vw5BasisVec (n - r₁) r₂ K 2)`, where
`l2OracleProg θ` acts by exact phase `e^{iθ}`. -/
theorem eval_layer2FiberProg_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ)
    (R₁ : SubsetCard n r₁) (hR₁_hit : (R₁.val ∩ Δ).card = 1) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    let K : Finset (Fin (n - r₁)) := Finset.univ.filter fun j ↦ l2CompEmb R₁ j ∈ Δ
    let res := (layer2FiberProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d R₁).eval
      (weightOracleStep M) G.weight (l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁)
    res ∈ (ℂ ∙ l2FiberEmbed hn (by omega) (by omega) hN₃ G R₁ (vw5BasisVec (n - r₁) r₂ K 2)) ∧
      (∀ θ : ℝ, (l2OracleProg (m := m) hn (by omega) (by omega) hN₃ d R₁ θ).eval
        (weightOracleStep M) G.weight res = Complex.exp (Complex.I * (θ : ℂ)) • res) ∧
      ‖res‖ = 1 := by
  intro hN₂ hN₃ K res
  have hr₁' : m < r₁ := by omega
  have hr₂' : m < r₂ := by omega
  have hr₂_ge2 : 2 ≤ r₂ := by omega
  have hK_map : K.map (l2CompEmb R₁).toEmbedding = Δ \ R₁.val := by
    ext v; simp only [Finset.mem_map, K, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, l2CompEmb_notMem R₁ j⟩
    · rintro ⟨hvΔ, hvR₁⟩
      have hv_comp : v ∈ Finset.univ \ R₁.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvR₁⟩
      set hcomp : (Finset.univ \ R₁.val).card = n - r₁ := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, R₁.prop]
      refine ⟨((Finset.univ \ R₁.val).orderIsoOfFin hcomp).symm ⟨v, hv_comp⟩, ?_, ?_⟩
      · have heq : l2CompEmb R₁ (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).symm ⟨v, hv_comp⟩) =
            v := congrArg Subtype.val (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).apply_symm_apply
              ⟨v, hv_comp⟩)
        rwa [heq]
      · exact congrArg Subtype.val (((Finset.univ \ R₁.val).orderIsoOfFin hcomp).apply_symm_apply
          ⟨v, hv_comp⟩)
  have hK_card : K.card = 2 := by
    have h1 := congrArg Finset.card hK_map
    rw [Finset.card_map, Finset.card_sdiff, hR₁_hit, hΔ.1] at h1; omega
  set t₂ := vwEedpT r₂
  set θ₁ := vwEedpTheta1 (n - r₁) r₂
  set θ₂ := vwEedpTheta2 (n - r₁) r₂
  set α := l2Angles (n - r₁) r₂
  set U := iterLinearIsometryEquiv (vertexWalkStep (n - r₁) r₂ θ₁ θ₂) t₂
  set Msub := l2MarkedSubspace (n - r₁) r₂ K
  set Wfull := ((markedPhaseShift Msub α.2).trans U).trans ((markedPhaseShift Msub α.1).trans U)
  have hwalk_pow : ∀ (t : ℕ) (φ : VertexWalkSpace (n - r₁) r₂),
      ((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t).eval
          (weightOracleStep M) G.weight (l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ φ) =
        l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ ((vertexWalkStep (n - r₁) r₂ θ₁ θ₂)^[t] φ) := by
    intro t φ; rw [QProg.eval_pow_apply]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        eval_l2WalkStepProg_embed hn hr₁' hr₂' hN₃ G R₁ θ₁ θ₂]
  have hres_eq : res =
      l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ (Wfull^[l2IterCount (n - r₁) r₂]
        (vertexWalkInit (n - r₁) r₂)) := by
    dsimp only [res, layer2FiberProg]
    rw [QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply,
      l2PrepUnitary_initState hn hr₁' hr₂' hN₂ hN₃ G R₁, QProg.eval_pow_apply]
    have hiter : ∀ k : ℕ,
        (((((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t₂).comp
            (l2OracleProg (m := m) hn hr₁' hr₂' hN₃ d R₁ α.1)).comp
          (((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t₂).comp
            (l2OracleProg (m := m) hn hr₁' hr₂' hN₃ d R₁ α.2))).eval
          (weightOracleStep M) G.weight)^[k]
          (l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ (vertexWalkInit (n - r₁) r₂)) =
        l2FiberEmbed hn hr₁' hr₂' hN₃ G R₁ (Wfull^[k] (vertexWalkInit (n - r₁) r₂)) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp only [QProg.eval_comp, LinearIsometryEquiv.trans_apply, Wfull, U,
          iterLinearIsometryEquiv_apply]
        rw [eval_l2OracleProg_marked_embed hn hm hr₁ hr₂ hN₃ hsmall G d huniq hΔ R₁ hR₁_hit α.2,
          hwalk_pow t₂,
          eval_l2OracleProg_marked_embed hn hm hr₁ hr₂ hN₃ hsmall G d huniq hΔ R₁ hR₁_hit α.1,
          hwalk_pow t₂]
    exact hiter (l2IterCount (n - r₁) r₂)
  have hex := layer2_exact_search_fixed_angles hK_card hr₂_ge2 hscale
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hex.1
  refine ⟨?_, ?_, ?_⟩
  · rw [hres_eq, ← hc, map_smul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro θ
    rw [hres_eq,
      eval_l2OracleProg_marked_embed hn hm hr₁ hr₂ hN₃ hsmall G d huniq hΔ R₁ hR₁_hit θ,
      markedPhaseShift_of_mem _ hex.2.1, map_smul]
  · rw [hres_eq, LinearIsometry.norm_map]; exact hex.2.2

/-- **Layer-2 Exactness on Unmarked `R₁`**: when no target triangle hits `R₁` in 1 vertex,
`layer2FiberProg` stays inside `range (l2FiberEmbed ... G R₁)` where `l2OracleProg θ` is the
identity. -/
theorem eval_layer2FiberProg_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (d : Fin M) (R₁ : SubsetCard n r₁)
    (hno : ∀ Δ : Finset (Fin n), IsTargetTriangle G d Δ → (R₁.val ∩ Δ).card ≠ 1) :
    let res := (layer2FiberProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).eval (weightOracleStep M)
      G.weight (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁)
    res ∈ (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁).toLinearMap.range ∧
      ∀ θ : ℝ, (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ θ).eval (weightOracleStep M) G.weight
        res = res := by
  intro res
  set t₂ := vwEedpT r₂
  set θ₁ := vwEedpTheta1 (n - r₁) r₂
  set θ₂ := vwEedpTheta2 (n - r₁) r₂
  set α := l2Angles (n - r₁) r₂
  have hwalk_pow : ∀ (t : ℕ) (φ : VertexWalkSpace (n - r₁) r₂),
      ((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t).eval
          (weightOracleStep M) G.weight (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ φ) =
        l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ ((vertexWalkStep (n - r₁) r₂ θ₁ θ₂)^[t] φ) := by
    intro t φ; rw [QProg.eval_pow_apply]
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        eval_l2WalkStepProg_embed hn hr₁ hr₂ hN₃ G R₁ θ₁ θ₂]
  have hmem : res ∈ (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁).toLinearMap.range := by
    dsimp only [res, layer2FiberProg]
    rw [QProg.eval_comp, QProg.eval_ofUnitary, LinearIsometryEquiv.trans_apply,
      l2PrepUnitary_initState hn hr₁ hr₂ hN₂ hN₃ G R₁, QProg.eval_pow_apply]
    have hiter : ∀ k : ℕ,
        (((((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t₂).comp
            (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ α.1)).comp
          (((l2WalkStepProg (M := M) (r₂ := r₂) (m := m) hn R₁ θ₁ θ₂).pow t₂).comp
            (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ α.2))).eval
          (weightOracleStep M) G.weight)^[k]
          (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁ (vertexWalkInit (n - r₁) r₂)) ∈
        (l2FiberEmbed hn hr₁ hr₂ hN₃ G R₁).toLinearMap.range := by
      intro k; induction k with
      | zero => exact ⟨_, rfl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨ψ, hψ⟩ := ih
        rw [← hψ, LinearIsometry.coe_toLinearMap]
        simp only [QProg.eval_comp, LinearIsometryEquiv.trans_apply]
        rw [eval_l2OracleProg_unmarked_embed hn hr₁ hr₂ hN₃ G d R₁ hno α.2,
          hwalk_pow t₂,
          eval_l2OracleProg_unmarked_embed hn hr₁ hr₂ hN₃ G d R₁ hno α.1,
          hwalk_pow t₂]
        exact ⟨_, rfl⟩
    exact hiter (l2IterCount (n - r₁) r₂)
  refine ⟨hmem, fun θ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hmem
  rw [← hψ, LinearIsometry.coe_toLinearMap]
  exact eval_l2OracleProg_unmarked_embed hn hr₁ hr₂ hN₃ G d R₁ hno θ ψ

/-! ### 2. Layer-1 Sub-Checker `B̄₁` (`layer1BarCheckFiber`) -/

/-- Exact `±1` Layer-1 subset phase oracle `A₂† ∘ O₂(π) ∘ A₂` on `L2FiberWork` (`2 q(A₂) + q(O₂)`
queries, always even). -/
noncomputable def l2CheckPhaseProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁) (hr₂ : m < r₂)
    (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M) (R₁ : SubsetCard n r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m) :=
  QProg.conjExact (layer2FiberProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁)
    (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ Real.pi)

@[simp] theorem queries_l2CheckPhaseProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    (l2CheckPhaseProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).queries =
      2 * (l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
        (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [l2CheckPhaseProg]

theorem even_queries_l2CheckPhaseProg {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    Even (l2CheckPhaseProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).queries := by
  rw [queries_l2CheckPhaseProg]
  refine ⟨l2IterCount (n - r₁) r₂ *
      (4 * r₁ * vwEedpT r₂ +
        2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)))) +
      (2 * l3IterCount n r₁ r₂ + 1) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)), ?_⟩
  ring

/-- **Layer-1 Sub-Checker `B̄₁` (`\bar{C}_1`, `main.tex:781`)**: concrete bit-flip program on
`L2FiberWork × Bool` using `2 q(A₂) + q(O₂) = O(n^(7.5/7))` queries. Flips the trailing `Bool`
ancilla iff `|R₁ ∩ Δ| = 1` and restores `|D(R₁)⟩` and all ancillas cleanly. -/
noncomputable def layer1BarCheckFiber {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    QProg (Fin n × Fin n) (WeightBits M) (L2FiberWork n M r₁ r₂ m × Bool) :=
  QProg.phaseToBitFlip (l2CheckPhaseProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁)
    (even_queries_l2CheckPhaseProg hn hr₁ hr₂ hN₂ hN₃ d R₁)

@[simp] theorem queries_layer1BarCheckFiber {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1) (d : Fin M)
    (R₁ : SubsetCard n r₁) :
    (layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).queries =
      2 * (l2IterCount (n - r₁) r₂ *
        (4 * r₁ * vwEedpT r₂ +
          2 * ((4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m))))) +
        (4 * l3IterCount n r₁ r₂ + 2) * (5 * (2 * m + 4 * l4T1 m * l4T2 r₁ r₂ m)) := by
  simp [layer1BarCheckFiber]

/-- When `|R₁ ∩ Δ| = 1`, `layer1BarCheckFiber` flips the trailing `Bool` qubit and restores
`l2FiberInitState`. -/
theorem eval_layer1BarCheckFiber_marked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hm : 1 ≤ m)
    (hr₁ : m + 2 ≤ r₁) (hr₂ : m + 2 ≤ r₂) (hscale : 32 * r₂ ≤ n - r₁)
    (hsmall : 10500 * ((m : ℝ) / (r₁ : ℝ) + (m : ℝ) / (r₂ : ℝ) + 1 / (m : ℝ)) ≤ 1 / 2)
    (G : WeightedGraph n M) (d : Fin M) (huniq : HasAtMostOneTargetTriangle G d)
    {Δ : Finset (Fin n)} (hΔ : IsTargetTriangle G d Δ)
    (R₁ : SubsetCard n r₁) (hR₁_hit : (R₁.val ∩ Δ).card = 1) (b : Bool) :
    let hN₂ : 0 < n - r₁ - r₂ := by omega
    let hN₃ : 0 < n - r₁ - r₂ - 1 := by omega
    (layer1BarCheckFiber (m := m) hn (by omega) (by omega) hN₂ hN₃ d R₁).eval
        (weightOracleStep M) G.weight
        (tensorBool (l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁) b) =
      tensorBool (l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁) (!b) := by
  intro hN₂ hN₃
  have h2 := eval_layer2FiberProg_marked hn hm hr₁ hr₂ hscale hsmall G d huniq hΔ R₁ hR₁_hit
  have hneg : (l2CheckPhaseProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d R₁).eval
      (weightOracleStep M) G.weight
      (l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁) =
      -(l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁) := by
    have h1 := QProg.eval_conjExact_eigen
      (layer2FiberProg (m := m) hn (by omega) (by omega) hN₂ hN₃ d R₁)
      (l2OracleProg (m := m) hn (by omega) (by omega) hN₃ d R₁ Real.pi)
      G.weight (l2FiberInitState hn (by omega) (by omega) hN₂ hN₃ G R₁) (-1)
      (by
        rw [h2.2.1 Real.pi, show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 by
          rw [mul_comm]; exact Complex.exp_pi_mul_I])
    rwa [neg_one_smul] at h1
  exact QProg.eval_phaseToBitFlip_neg _ _ G.weight _ hneg b

/-- When no target triangle hits `R₁` in 1 vertex, `layer1BarCheckFiber` leaves the trailing `Bool`
qubit and `l2FiberInitState` unchanged. -/
theorem eval_layer1BarCheckFiber_unmarked {n M r₁ r₂ m : ℕ} (hn : 0 < n) (hr₁ : m < r₁)
    (hr₂ : m < r₂) (hN₂ : 0 < n - r₁ - r₂) (hN₃ : 0 < n - r₁ - r₂ - 1)
    (G : WeightedGraph n M) (d : Fin M) (R₁ : SubsetCard n r₁)
    (hno : ∀ Δ : Finset (Fin n), IsTargetTriangle G d Δ → (R₁.val ∩ Δ).card ≠ 1) (b : Bool) :
    (layer1BarCheckFiber (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).eval (weightOracleStep M) G.weight
        (tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁) b) =
      tensorBool (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁) b := by
  have h2 := eval_layer2FiberProg_unmarked hn hr₁ hr₂ hN₂ hN₃ G d R₁ hno
  have hpos : (l2CheckPhaseProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁).eval (weightOracleStep M)
      G.weight (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁) =
      l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁ := by
    have h1 := QProg.eval_conjExact_eigen
      (layer2FiberProg (m := m) hn hr₁ hr₂ hN₂ hN₃ d R₁)
      (l2OracleProg (m := m) hn hr₁ hr₂ hN₃ d R₁ Real.pi)
      G.weight (l2FiberInitState hn hr₁ hr₂ hN₂ hN₃ G R₁) 1
      (by rw [one_smul]; exact h2.2 Real.pi)
    rwa [one_smul] at h1
  exact QProg.eval_phaseToBitFlip_pos _ _ G.weight _ hpos b

end Papers.arxiv_2309_13268
