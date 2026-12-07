module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12028.KrssEmbedding

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Size-Ramsey Numbers of Structurally Sparse Graphs: Main Theorems

Proves Lemma 3.6 (`\label{lem:blowupsizeramsey}`, `main.tex:574–576, 612–631`) together with the
`s = 1` sharpness disproof `not_exists_blowup_log_bound_at_s_eq_one`, Theorem 1.1
(`\label{thm:main-treewidth}`, `main.tex:306–312, 578–583`), and Theorem 1.2 (`\label{thm:main}`,
`main.tex:327–331`) including the planar specialization and `C_4` witness.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Edgeless / Trivial Graph Helpers and `s = 1` Boundary Sharpness -/

private lemma diagSizeRamseyNumber_eq_zero_of_bot {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Finite V]
    {H : SimpleGraph V} (hbot : H = ⊥) : SimpleGraph.diagSizeRamseyNumber k H = 0 := by
  have hram : (⊥ : SimpleGraph V).IsEdgeRamsey (fun _ : Fin k ↦ H) := by
    rw [SimpleGraph.isEdgeRamsey_iff]
    exact fun _ ↦ ⟨⟨0, hk⟩, ⟨⟨⟨id, fun h ↦ by rw [hbot] at h; exact False.elim h⟩,
      Function.injective_id⟩⟩⟩
  exact Nat.eq_zero_of_le_zero ((SimpleGraph.diagSizeRamseyNumber_le_ncard_edgeSet hram).trans
    (by simp))

private lemma bot_of_card_le_one {V : Type*} [Finite V] (H : SimpleGraph V)
    (hcard : Nat.card V ≤ 1) : H = ⊥ := by
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hsub : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp hcard
  exact H.ne_of_adj huv (hsub.elim u v)

private lemma bot_of_ncard_neighborSet_zero {V : Type*} [Finite V] (H : SimpleGraph V)
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ 0) : H = ⊥ := by
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  intro huv
  have hemp : H.neighborSet u = ∅ :=
    (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (Nat.eq_zero_of_le_zero (hdeg u))
  exact Set.notMem_empty v (hemp ▸ huv)

private lemma card_le_mul_of_isContained_strongProd {V : Type*} [Finite V] {τ s : ℕ}
    {T : SimpleGraph (Fin τ)} {H : SimpleGraph V}
    (hHS : H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)) :
    Nat.card V ≤ τ * s := by
  cases nonempty_fintype V
  obtain ⟨f⟩ := hHS
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

private lemma log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

/-- **Boundary sharpness at `s = 1` in Lemma 3.6 (`main.tex:574–576`)**: on `P_2` (`n = 2`,
`τ = 2`, `s = 1`, `k = 2`, `Δ = 1`, `d = 1`) with `c_s = (1 / 2) * exp(-√(log 2)) > 0`, the
hypothesis `c_s * exp(√(log n)) ≤ s` holds at `s = 1`, yet `(Real.log s / s) ^ (1 / Δ) = 0` while
`1 ≤ diagSizeRamseyNumber 2 (pathGraph 2)`. Thus `2 ≤ s` (automatic for `n ≥ n₀(c_s)`) or clamping
`max 1 (Real.log s)` is essential. -/
theorem not_exists_blowup_log_bound_at_s_eq_one :
    ∃ c_s : ℝ, 0 < c_s ∧ ¬ ∃ C_b : ℝ, 0 < C_b ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 1 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ 1) →
        ∀ (H : SimpleGraph (Fin 2)), (∀ v : Fin 2, (H.neighborSet v).ncard ≤ 1) →
          c_s * Real.exp (Real.sqrt (Real.log (Nat.card (Fin 2) : ℝ))) ≤ (s : ℝ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          (SimpleGraph.diagSizeRamseyNumber 2 H : ℝ) ≤
            C_b * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (1 : ℝ)) := by
  refine ⟨(1 / 2) * Real.exp (-Real.sqrt (Real.log 2)), by positivity, ?_⟩
  rintro ⟨C_b, _, hbound⟩
  let T : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
  have hT_deg : ∀ u : Fin 2, (T.neighborSet u).ncard ≤ 1 := fun u ↦ by
    rw [T.ncard_neighborSet u, ← T.card_neighborFinset_eq_degree]
    refine (card_le_card (s := T.neighborFinset u) (t := univ.erase u) (fun v hv ↦ ?_)).trans
      (by simp)
    exact mem_erase.mpr ⟨(T.ne_of_adj ((T.mem_neighborFinset _ _).mp hv)).symm, mem_univ v⟩
  have hcs_le : (1 / 2) * Real.exp (-Real.sqrt (Real.log 2)) *
      Real.exp (Real.sqrt (Real.log (Nat.card (Fin 2) : ℝ))) ≤ ((1 : ℕ) : ℝ) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; norm_num
  have hemb : T ⊑ T ⊠ SimpleGraph.completeGraph (Fin 1) :=
    ⟨⟨⟨fun u ↦ (u, 0), fun {u v} huv ↦
      SimpleGraph.strongProd_adj.mpr ⟨fun h ↦ T.ne_of_adj huv (Prod.ext_iff.mp h).1,
        Or.inr huv, Or.inl rfl⟩⟩,
      fun u v h ↦ (Prod.ext_iff.mp h).1⟩⟩
  have hle := hbound (τ := 2) (s := 1) (by omega) le_rfl T
    (SimpleGraph.isTree_pathGraph.mpr (by omega)) hT_deg T hT_deg hcs_le hemb
  simp only [Nat.cast_one, Real.log_one, div_one, Real.rpow_one, mul_zero] at hle
  have hpos : 1 ≤ SimpleGraph.diagSizeRamseyNumber 2 T := by
    rw [SimpleGraph.le_diagSizeRamseyNumber_iff]
    intro N F hF
    rw [SimpleGraph.isEdgeRamsey_iff] at hF
    obtain ⟨i, ⟨φ⟩⟩ := hF (fun _ ↦ 0)
    have hadj01 : T.Adj 0 1 := by simp [T, SimpleGraph.pathGraph_adj]
    have hFadj : F.Adj (φ 0) (φ 1) := ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp
      (φ.toHom.map_adj hadj01)).1
    exact (Set.ncard_pos (Set.toFinite F.edgeSet)).mpr ⟨s(φ 0, φ 1), hFadj⟩
  have hposR : (1 : ℝ) ≤ (SimpleGraph.diagSizeRamseyNumber 2 T : ℝ) := by exact_mod_cast hpos
  linarith

/-! ### 2. Proof of Lemma 3.6 (`\label{lem:blowupsizeramsey}`, `main.tex:574–576, 612–631`) -/

private lemma induced_forest_reduction {V_H : Type*} [Fintype V_H] [Nonempty V_H]
    {τ s d Δ₃ : ℕ} {T : SimpleGraph (Fin τ)} (hT : T.IsTree)
    (hTdeg : ∀ u : Fin τ, (T.neighborSet u).ncard ≤ d)
    {H : SimpleGraph V_H} (hHS : H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)) :
    ∃ (τ' : ℕ) (R₀ : SimpleGraph (Fin τ')),
      1 ≤ τ' ∧ τ' ≤ τ ∧ τ' ≤ Fintype.card V_H ∧
      (∀ u : Fin τ', (R₀.neighborSet u).ncard ≤ d) ∧
      (R₀ ⊠ SimpleGraph.completeGraph (Fin Δ₃)).treewidth ≤ 2 * Δ₃ - 1 ∧
      H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s) := by
  classical
  obtain ⟨f_HS⟩ := hHS
  let S_T : Finset (Fin τ) := (Finset.univ : Finset V_H).image fun v ↦ (f_HS v).1
  have hST_ne : S_T.Nonempty := Finset.univ_nonempty.image _
  let τ' : ℕ := #S_T
  have hτ'1 : 1 ≤ τ' := hST_ne.card_pos
  have hτ'_τ : τ' ≤ τ := (card_le_univ S_T).trans_eq (Fintype.card_fin τ)
  have hτ'_n : τ' ≤ Fintype.card V_H := card_image_le.trans_eq card_univ
  let e_T : Fin τ' ≃ (S_T : Set (Fin τ)) :=
    Fintype.equivOfCardEq ((Fintype.card_fin τ').trans (Fintype.card_coe S_T).symm)
  let embT : Fin τ' ↪ Fin τ := ⟨fun i ↦ (e_T i).1, fun i j h ↦ e_T.injective (Subtype.ext h)⟩
  let R₀ : SimpleGraph (Fin τ') := T.comap embT
  have hR₀_deg : ∀ u : Fin τ', (R₀.neighborSet u).ncard ≤ d := fun u ↦ by
    have hsub : embT '' R₀.neighborSet u ⊆ T.neighborSet (embT u) := by
      rintro _ ⟨w, hw, rfl⟩; exact hw
    exact ((Set.ncard_image_of_injective _ embT.injective).symm.trans_le
      (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (hTdeg (embT u))
  have htw : (R₀ ⊠ SimpleGraph.completeGraph (Fin Δ₃)).treewidth ≤ 2 * Δ₃ - 1 := by
    let g_prod : Fin τ' × Fin Δ₃ → Fin τ × Fin Δ₃ := fun p ↦ (embT p.1, p.2)
    have hg_inj : Function.Injective g_prod := fun ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h ↦
      Prod.ext (embT.injective (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
    have hminor : (R₀ ⊠ SimpleGraph.completeGraph (Fin Δ₃)).IsMinor
        (T ⊠ SimpleGraph.completeGraph (Fin Δ₃)) :=
      SimpleGraph.IsMinor.of_injective_of_adj hg_inj fun a b hab ↦ by
        rcases SimpleGraph.strongProd_adj.mp hab with ⟨hne, hp1, hp2⟩
        refine SimpleGraph.strongProd_adj.mpr
          ⟨fun h ↦ hne (hg_inj h), hp1.imp (congrArg embT) id, hp2⟩
    exact hminor.treewidth_le.trans (treewidth_strongProd_completeGraph_fin_le hT Δ₃)
  have hH_R₀ : H ⊑ R₀ ⊠ SimpleGraph.completeGraph (Fin s) := by
    let g_H : V_H → Fin τ' × Fin s := fun v ↦
      (e_T.symm ⟨(f_HS v).1, mem_image_of_mem _ (mem_univ v)⟩, (f_HS v).2)
    have hgH_inj : Function.Injective g_H := fun u v h ↦ by
      have h1 := congrArg Subtype.val (e_T.symm.injective (Prod.ext_iff.mp h).1)
      exact f_HS.injective (Prod.ext h1 (Prod.ext_iff.mp h).2)
    refine ⟨⟨⟨g_H, fun {u v} huv ↦ ?_⟩, hgH_inj⟩⟩
    have huv_map : (T ⊠ SimpleGraph.completeGraph (Fin s)).Adj (f_HS u) (f_HS v) :=
      f_HS.toHom.map_adj huv
    rcases SimpleGraph.strongProd_adj.mp huv_map with ⟨_, hp1, hp2⟩
    refine SimpleGraph.strongProd_adj.mpr ⟨fun h ↦ H.ne_of_adj huv (hgH_inj h), ?_, hp2⟩
    rcases hp1 with h_eq | h_adj
    · exact Or.inl (congrArg e_T.symm (Subtype.ext h_eq))
    · right
      have heu : embT (g_H u).1 = (f_HS u).1 := congrArg Subtype.val (e_T.apply_symm_apply _)
      have hev : embT (g_H v).1 = (f_HS v).1 := congrArg Subtype.val (e_T.apply_symm_apply _)
      change T.Adj (embT (g_H u).1) (embT (g_H v).1)
      rwa [heu, hev]
  exact ⟨τ', R₀, hτ'1, hτ'_τ, hτ'_n, hR₀_deg, htw, hH_R₀⟩

private def blowupHostPart (N_R m_blk : ℕ) (r : Fin N_R) : Finset (Fin (N_R * m_blk)) :=
  (Finset.univ : Finset (Fin m_blk)).map
    ((⟨fun z ↦ (r, z), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ :
      Fin m_blk ↪ Fin N_R × Fin m_blk).trans finProdFinEquiv.toEmbedding)

private lemma mem_blowupHostPart {N_R m_blk : ℕ} {r : Fin N_R} {x : Fin (N_R * m_blk)} :
    x ∈ blowupHostPart N_R m_blk r ↔ (finProdFinEquiv.symm x).1 = r := by
  simp only [blowupHostPart, mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦ ⟨(finProdFinEquiv.symm x).2, ?_⟩⟩
  · rw [← hz, Equiv.symm_apply_apply]; rfl
  · exact finProdFinEquiv.symm.injective
      (by rw [Equiv.symm_apply_apply]; exact Prod.ext hx.symm rfl)

private lemma pairwise_disjoint_blowupHostPart (N_R m_blk : ℕ) :
    Pairwise fun r₁ r₂ : Fin N_R ↦ Disjoint (blowupHostPart N_R m_blk r₁)
      (blowupHostPart N_R m_blk r₂) := by
  intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro x h₁ h₂
  exact hne ((mem_blowupHostPart.mp h₁).symm.trans (mem_blowupHostPart.mp h₂))

private lemma card_blowupHostPart (N_R m_blk : ℕ) (r : Fin N_R) :
    #(blowupHostPart N_R m_blk r) = m_blk :=
  (card_map _).trans (card_univ.trans (Fintype.card_fin m_blk))

private lemma exists_good_blowup_raw_host
    {Δ C_R Δ₃ n s C' N_R m_blk : ℕ} {lam γ ρ μ η c_exp : ℝ}
    {ε_seq : Fin (2 * Δ + 1) → ℝ} (p : unitInterval)
    (R : SimpleGraph (Fin N_R))
    (Ball_R : Fin N_R → Finset (Fin (N_R * m_blk)))
    (hn3 : 3 ≤ n) (hs1 : 1 ≤ s) (hm_blk1 : 1 ≤ m_blk) (hs_le_mblk : s ≤ m_blk)
    (hNR_n : N_R ≤ (C_R * Δ₃) * n) (hn_poly : 4 * (C_R * Δ₃ + 2) ^ 2 + 3 ≤ n)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hc_exp : 0 < c_exp)
    (hp_pos : 0 < (p : ℝ))
    (hps_unif : 300 / lam ^ 4 ≤ (p : ℝ) * (s : ℝ))
    (hsp_cexp : (24 / c_exp) * Real.log (s : ℝ) ≤ (s : ℝ) * (p : ℝ) ^ (Δ - 2))
    (hlogs_pos : 0 < Real.log (s : ℝ))
    (hlogn_le_4logs2 : Real.log (n : ℝ) ≤ 4 * (Real.log (s : ℝ)) ^ 2)
    (hlogs2_le_4s : (Real.log (s : ℝ)) ^ 2 ≤ 4 * (s : ℝ))
    (hBall_lb : ∀ r : Fin N_R, (s : ℝ) ≤ (#(Ball_R r) : ℝ))
    (hcong_at_p : ∀ r : Fin N_R,
      (SimpleGraph.binomialRandom (Fin (N_R * m_blk)) p).real
        {G_raw | ¬ ∀ j ∈ Finset.Icc 1 Δ,
          HasCongestionProperty (G_raw.induce (Ball_R r : Set (Fin (N_R * m_blk)))) j
            (p : ℝ) (1 / (C' : ℝ))} ≤
        Real.exp (-100 * (Real.log (#(Ball_R r) : ℝ)) ^ 2))
    (hinh_at_p : ∀ r : Fin N_R,
      (SimpleGraph.binomialRandom (Fin (N_R * m_blk)) p).real
        {G_raw | ¬ ∀ j : Fin (2 * Δ),
          HasDensenessProperty (G_raw.induce (Ball_R r : Set (Fin (N_R * m_blk)))) Δ γ ρ
            (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)} ≤
        (#(Ball_R r) : ℝ) ^ (-(c_exp * (#(Ball_R r) : ℝ) * (p : ℝ) ^ (Δ - 2)))) :
    ∃ G_raw : SimpleGraph (Fin (N_R * m_blk)),
      (∀ [DecidableRel G_raw.Adj] ⦃x y : Fin N_R⦄, R.Adj x y →
        G_raw.IsBipartiteSparseUniform lam (p : ℝ)
          (blowupHostPart N_R m_blk x) (blowupHostPart N_R m_blk y)) ∧
      ∀ r : Fin N_R,
        (∀ j ∈ Finset.Icc 1 Δ,
          HasCongestionProperty (G_raw.induce (Ball_R r : Set (Fin (N_R * m_blk)))) j
            (p : ℝ) (1 / (C' : ℝ))) ∧
        (∀ j : Fin (2 * Δ),
          HasDensenessProperty (G_raw.induce (Ball_R r : Set (Fin (N_R * m_blk)))) Δ γ ρ
            (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)) := by
  classical
  let V_host := Fin (N_R * m_blk)
  let part : Fin N_R → Finset V_host := blowupHostPart N_R m_blk
  let μ_host : MeasureTheory.Measure (SimpleGraph V_host) :=
    SimpleGraph.binomialRandom V_host p
  have hμ_fin : μ_host Set.univ ≠ ⊤ := measure_ne_top _ _
  have hμ_univ : μ_host.real Set.univ = 1 := probReal_univ
  obtain ⟨OrderedR, hOrderedR_def⟩ : ∃ ord : Finset (Fin N_R × Fin N_R),
      ord = {xy ∈ (Finset.univ : Finset (Fin N_R)) ×ˢ (Finset.univ : Finset (Fin N_R)) |
        R.Adj xy.1 xy.2} := ⟨_, rfl⟩
  let badUnif (xy : Fin N_R × Fin N_R) : Set (SimpleGraph V_host) :=
    {G_raw | ¬ G_raw.IsBipartiteSparseUniform lam (p : ℝ) (part xy.1) (part xy.2)}
  let badCong (r : Fin N_R) : Set (SimpleGraph V_host) :=
    {G_raw | ¬ ∀ j ∈ Finset.Icc 1 Δ,
      HasCongestionProperty (G_raw.induce (Ball_R r : Set V_host)) j (p : ℝ) (1 / (C' : ℝ))}
  let badDense (r : Fin N_R) : Set (SimpleGraph V_host) :=
    {G_raw | ¬ ∀ j : Fin (2 * Δ),
      HasDensenessProperty (G_raw.induce (Ball_R r : Set V_host)) Δ γ ρ
        (ε_seq j.succ) (ε_seq j.castSucc) μ η (p : ℝ)}
  let goodEv : Set (SimpleGraph V_host) :=
    {G_raw | (∀ xy ∈ OrderedR, G_raw ∉ badUnif xy) ∧
      ∀ r : Fin N_R, G_raw ∉ badCong r ∧ G_raw ∉ badDense r}
  have hunif_prob : ∀ xy ∈ OrderedR,
      μ_host.real (badUnif xy) ≤ Real.exp (-6 * Real.log (n : ℝ)) := by
    rintro ⟨x, y⟩ hxy
    rw [hOrderedR_def] at hxy
    have hadj : R.Adj x y := (mem_filter.mp hxy).2
    have hprob := SimpleGraph.binomialRandom_not_isBipartiteSparseUniform_le
      (pairwise_disjoint_blowupHostPart N_R m_blk (R.ne_of_adj hadj)) hm_blk1
      (card_blowupHostPart N_R m_blk x) (card_blowupHostPart N_R m_blk y) hlam0 hlam1 hp_pos
    have h2pow : (2 : ℝ) ^ (2 * m_blk + 1) ≤ Real.exp (3 * (m_blk : ℝ)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (2 * m_blk + 1) ≤ (Real.exp 1) ^ (2 * m_blk + 1) :=
            pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp ((2 * m_blk + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (3 * (m_blk : ℝ)) := Real.exp_le_exp.mpr (by
            push_cast; have h1m : (1 : ℝ) ≤ (m_blk : ℝ) := by exact_mod_cast hm_blk1
            linarith only [h1m])
    have hpm_ge : 300 / lam ^ 4 ≤ (p : ℝ) * (m_blk : ℝ) :=
      hps_unif.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs_le_mblk) hp_pos.le)
    have h100 : 100 * (m_blk : ℝ) ≤ (lam ^ 4 / 3) * (p : ℝ) * (m_blk : ℝ) ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hpm_ge (by positivity : 0 ≤ lam ^ 4 / 3)
      have heq1 : (lam ^ 4 / 3) * (300 / lam ^ 4) = 100 := by
        have hne : lam ^ 4 ≠ 0 := pow_ne_zero 4 hlam0.ne'
        rw [div_mul_div_comm, mul_comm (lam ^ 4), mul_div_mul_right _ _ hne]; norm_num
      have hm2 := mul_le_mul_of_nonneg_right (heq1 ▸ hm1) (Nat.cast_nonneg (α := ℝ) m_blk)
      have hr : (lam ^ 4 / 3) * ((p : ℝ) * (m_blk : ℝ)) * (m_blk : ℝ) =
          (lam ^ 4 / 3) * (p : ℝ) * (m_blk : ℝ) ^ 2 := by ring
      linarith only [hm2, hr]
    refine hprob.trans ((mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hs_mblkR : (s : ℝ) ≤ (m_blk : ℝ) := Nat.cast_le.mpr hs_le_mblk
    linarith only [h100, hs_mblkR, hlogn_le_4logs2, hlogs2_le_4s]
  have hball_prob : ∀ r : Fin N_R,
      μ_host.real (badCong r ∪ badDense r) ≤ 2 * Real.exp (-6 * Real.log (n : ℝ)) := by
    intro r
    have hBr_ge_s : (s : ℝ) ≤ (#(Ball_R r) : ℝ) := hBall_lb r
    have hBr1 : 1 ≤ #(Ball_R r) := hs1.trans (Nat.cast_le.mp hBr_ge_s)
    have hs_posR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hlg_Br : Real.log (s : ℝ) ≤ Real.log (#(Ball_R r) : ℝ) :=
      Real.log_le_log hs_posR hBr_ge_s
    have hc_p : μ_host.real (badCong r) ≤ Real.exp (-6 * Real.log (n : ℝ)) := by
      refine (hcong_at_p r).trans (Real.exp_le_exp.mpr ?_)
      have hsq_mono : (Real.log (s : ℝ)) ^ 2 ≤ (Real.log (#(Ball_R r) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogs_pos.le hlg_Br 2
      have hsq_nn : 0 ≤ (Real.log (s : ℝ)) ^ 2 := sq_nonneg _
      linarith only [hsq_mono, hlogn_le_4logs2, hsq_nn]
    have hd_p : μ_host.real (badDense r) ≤ Real.exp (-6 * Real.log (n : ℝ)) := by
      refine (hinh_at_p r).trans ?_
      rw [← exp_neg_mul_log_eq_rpow hBr1]; refine Real.exp_le_exp.mpr ?_
      have hm1 := mul_le_mul_of_nonneg_left hsp_cexp hc_exp.le
      have heq1 : c_exp * ((24 / c_exp) * Real.log (s : ℝ)) = 24 * Real.log (s : ℝ) := by
        field_simp
      have hm2 : c_exp * ((s : ℝ) * (p : ℝ) ^ (Δ - 2)) ≤
          c_exp * (#(Ball_R r) : ℝ) * (p : ℝ) ^ (Δ - 2) := by
        calc c_exp * ((s : ℝ) * (p : ℝ) ^ (Δ - 2))
            = (c_exp * (p : ℝ) ^ (Δ - 2)) * (s : ℝ) := by ring
          _ ≤ (c_exp * (p : ℝ) ^ (Δ - 2)) * (#(Ball_R r) : ℝ) :=
              mul_le_mul_of_nonneg_left hBr_ge_s (mul_nonneg hc_exp.le (pow_nonneg hp_pos.le _))
          _ = c_exp * (#(Ball_R r) : ℝ) * (p : ℝ) ^ (Δ - 2) := by ring
      have h24 : 24 * (Real.log (s : ℝ)) ^ 2 ≤
          c_exp * (#(Ball_R r) : ℝ) * (p : ℝ) ^ (Δ - 2) * Real.log (#(Ball_R r) : ℝ) := by
        calc 24 * (Real.log (s : ℝ)) ^ 2 = (24 * Real.log (s : ℝ)) * Real.log (s : ℝ) := by ring
          _ ≤ (c_exp * (#(Ball_R r) : ℝ) * (p : ℝ) ^ (Δ - 2)) * Real.log (#(Ball_R r) : ℝ) :=
              mul_le_mul ((heq1.symm.trans_le hm1).trans hm2) hlg_Br hlogs_pos.le
                (mul_nonneg (mul_nonneg hc_exp.le (Nat.cast_nonneg _)) (pow_nonneg hp_pos.le _))
      linarith only [h24, hlogn_le_4logs2]
    exact (measureReal_union_le _ _).trans ((add_le_add hc_p hd_p).trans_eq (two_mul _).symm)
  have hgood_ne : goodEv.Nonempty := by
    have hcompl_sub : goodEvᶜ ⊆
        (⋃ xy ∈ OrderedR, badUnif xy) ∪
          ⋃ r ∈ (Finset.univ : Finset (Fin N_R)), (badCong r ∪ badDense r) := by
      intro G_raw hG; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, mem_univ, true_and, exists_prop, not_or,
        not_exists, not_and] at hnot
      exact hG ⟨fun xy hxy hb ↦ hnot.1 xy hxy hb,
        fun r ↦ ⟨fun hc ↦ (hnot.2 r).1 hc, fun hd ↦ (hnot.2 r).2 hd⟩⟩
    have hcompl_lt1 : μ_host.real goodEvᶜ < 1 := by
      have h1 : μ_host.real goodEvᶜ ≤
          ((#OrderedR : ℝ) + 2 * (N_R : ℝ)) * Real.exp (-6 * Real.log (n : ℝ)) := by
        calc μ_host.real goodEvᶜ
            ≤ μ_host.real (⋃ xy ∈ OrderedR, badUnif xy) +
                μ_host.real (⋃ r ∈ (Finset.univ : Finset (Fin N_R)), (badCong r ∪ badDense r)) :=
              (measureReal_mono hcompl_sub (ne_top_of_le_ne_top hμ_fin
                (MeasureTheory.measure_mono (Set.subset_univ _)))).trans (measureReal_union_le _ _)
          _ ≤ (∑ _xy ∈ OrderedR, Real.exp (-6 * Real.log (n : ℝ))) +
                ∑ _r ∈ (Finset.univ : Finset (Fin N_R)), 2 * Real.exp (-6 * Real.log (n : ℝ)) :=
              add_le_add
                ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans (sum_le_sum hunif_prob))
                ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans
                  (sum_le_sum fun r _ ↦ hball_prob r))
          _ = ((#OrderedR : ℝ) + 2 * (N_R : ℝ)) * Real.exp (-6 * Real.log (n : ℝ)) := by
              rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
              ring
      refine h1.trans_lt ?_
      have hOrd_le : #OrderedR ≤ N_R ^ 2 := by
        rw [hOrderedR_def]; exact (card_le_card (filter_subset _ _)).trans (by simp [sq])
      have htot_cnt : (#OrderedR : ℝ) + 2 * (N_R : ℝ) ≤
          (((C_R * Δ₃ + 2) ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
        have hnat : #OrderedR + 2 * N_R ≤ (C_R * Δ₃ + 2) ^ 2 * n ^ 2 := by
          have hNR2 : N_R ^ 2 ≤ (C_R * Δ₃) ^ 2 * n ^ 2 :=
            (Nat.pow_le_pow_left hNR_n 2).trans_eq (by ring)
          have h2NR : 2 * N_R ≤ 2 * (C_R * Δ₃) * n ^ 2 := by
            calc 2 * N_R ≤ 2 * ((C_R * Δ₃) * n) := Nat.mul_le_mul_left 2 hNR_n
              _ ≤ 2 * ((C_R * Δ₃) * n ^ 2) := Nat.mul_le_mul_left 2
                  (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) n))
              _ = 2 * (C_R * Δ₃) * n ^ 2 := by ring
          calc #OrderedR + 2 * N_R
              ≤ (C_R * Δ₃) ^ 2 * n ^ 2 + 2 * (C_R * Δ₃) * n ^ 2 :=
                Nat.add_le_add (hOrd_le.trans hNR2) h2NR
            _ ≤ ((C_R * Δ₃) ^ 2 + 4 * (C_R * Δ₃) + 4) * n ^ 2 := by
                rw [← Nat.add_mul]
                exact Nat.mul_le_mul_right _
                  ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) _).trans
                    (Nat.le_add_right _ 4))
            _ = (C_R * Δ₃ + 2) ^ 2 * n ^ 2 := by ring
        exact_mod_cast hnat
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 3).trans_le hn3)
      have hexp6 : Real.exp (-6 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 6 := by
        rw [show -6 * Real.log (n : ℝ) = -((6 : ℕ) * Real.log (n : ℝ)) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
      rw [hexp6]
      have hn_large : 4 * (((C_R * Δ₃ + 2) ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
        have hnat : 4 * (C_R * Δ₃ + 2) ^ 2 < n :=
          lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hn_poly
        exact_mod_cast hnat
      have hcoef_lt : (((C_R * Δ₃ + 2) ^ 2 : ℕ) : ℝ) < (n : ℝ) := by
        have hc_nn : (0 : ℝ) ≤ (((C_R * Δ₃ + 2) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith only [hn_large, hc_nn]
      have hn_ge1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr ((by decide : 1 ≤ 3).trans hn3)
      calc ((#OrderedR : ℝ) + 2 * (N_R : ℝ)) * (1 / (n : ℝ) ^ 6)
          ≤ ((((C_R * Δ₃ + 2) ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_right htot_cnt (by positivity)
        _ < ((n : ℝ) * (n : ℝ) ^ 2) / (n : ℝ) ^ 6 := by
            rw [mul_one_div]
            exact div_lt_div_of_pos_right
              (mul_lt_mul_of_pos_right hcoef_lt (pow_pos hn_pos 2)) (pow_pos hn_pos 6)
        _ ≤ 1 := by
            rw [div_le_one (pow_pos hn_pos 6), ← pow_succ']
            exact pow_le_pow_right₀ hn_ge1R (by decide : 3 ≤ 6)
    have hsum : μ_host.real goodEv + μ_host.real goodEvᶜ = 1 :=
      (MeasureTheory.measureReal_add_measureReal_compl goodEv.toFinite.measurableSet).trans hμ_univ
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    nth_rw 1 [hemp] at hsum; rw [MeasureTheory.measureReal_empty, zero_add] at hsum
    exact hcompl_lt1.ne hsum
  obtain ⟨G_raw, hG_unif_all, hG_balls⟩ := hgood_ne
  refine ⟨G_raw, fun [_] ⦃x y⦄ hxy ↦ ?_,
    fun r ↦ ⟨not_not.mp (hG_balls r).1, not_not.mp (hG_balls r).2⟩⟩
  convert not_not.mp (hG_unif_all (x, y) ?_)
  rw [hOrderedR_def]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ x, mem_univ y⟩, hxy⟩

private lemma diagSizeRamseyNumber_le_blowup_ge_two.{u}
    {k Δ : ℕ} (d : ℕ) (hk : 1 ≤ k) (hΔ2 : 2 ≤ Δ) {c_s : ℝ} (hcs : 0 < c_s) :
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 2 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
          (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
          c_s * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (s : ℝ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
            C_b * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
  have hΔ1 : 1 ≤ Δ := by omega
  let Δ₃ : ℕ := krssTildeDelta Δ
  have hΔ₃1 : 1 ≤ Δ₃ := one_le_krssTildeDelta Δ
  obtain ⟨C_R, hCR1, hR_host⟩ := exists_host_graph_bounded_treewidth.{0}
    k ((d + 1) * Δ₃) (2 * Δ₃ - 1) hk (Nat.mul_pos (Nat.succ_pos d) hΔ₃1) (by omega)
  let ρ : ℝ := 1 / (2 * (k : ℝ))
  have hρ₀ : 0 < ρ := by positivity
  have hρ₁ : ρ ≤ 1 := by
    dsimp [ρ]; rw [div_le_one (by positivity)]
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let μ : ℝ := 1 / (4 * ((Δ : ℝ) ^ 2) + 1)
  have hμ₀ : 0 < μ := by positivity
  let ε_cap : ℝ := min (ρ / 2) (1 / (4 * (Δ : ℝ) + 1))
  have hε_cap₀ : 0 < ε_cap := lt_min (by positivity) (by positivity)
  obtain ⟨η, hη₀, hinh_eps⟩ := exists_eta_eps_regularity_inheritance_induce.{0} hΔ2 hρ₀ hμ₀
  obtain ⟨ε_seq, hε0, hmono, hε_top_both, hγ_inh⟩ :=
    hinh_eps (Δ' := 2 * Δ) (by omega) (lt_min hε_cap₀ hη₀)
  have hε_top : ε_seq (Fin.last (2 * Δ)) ≤ ε_cap := hε_top_both.trans (min_le_left _ _)
  have hε_η : ε_seq (Fin.last (2 * Δ)) ≤ η := hε_top_both.trans (min_le_right _ _)
  obtain ⟨M, lam, hM1, hlam0, hlam_eq, N₀, hN₀1, hget_reg⟩ :=
    exists_regularity_in_colored_blowup_mul.{0} hk C_R hε0
  have hlam1 : lam ≤ 1 := by
    rw [hlam_eq]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hM1)
  let L_cov : ℕ := (C_R + 1) * M
  have hL1 : 1 ≤ L_cov := Nat.mul_pos (Nat.succ_pos C_R) hM1
  let γ : ℝ := 1 / ((2 / ρ) ^ (Δ - 1) * (L_cov : ℝ))
  obtain ⟨C_inh, c_exp, hC_inh, hc_exp, hinh_fail⟩ := hγ_inh (γ := γ) (by positivity)
  obtain ⟨C', hC'_N₀, hC'_large⟩ :
      ∃ C' : ℕ, N₀ ≤ C' ∧ (6 * (L_cov : ℝ) + 2) * (2 ^ (Δ + 1) / ρ ^ Δ) ≤ (C' : ℝ) :=
    ⟨max N₀ (⌈(6 * (L_cov : ℝ) + 2) * (2 ^ (Δ + 1) / ρ ^ Δ)⌉₊ + 1), le_max_left _ _,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right N₀ _)))⟩
  have hC'1 : 1 ≤ C' := hN₀1.trans hC'_N₀
  obtain ⟨C_cong, hC_cong, hcong_fail⟩ :=
    exists_congestion_fail_prob_le_induce.{0} hΔ1 (ξ := 1 / (C' : ℝ)) (by positivity)
  let C : ℝ := max (max C_inh C_cong + 1) (24 / c_exp + 2)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by linarith [le_max_left C_inh C_cong]) (le_max_left _ _)
  let B_unif : ℝ := 300 / lam ^ 4 + 2
  let S_min : ℝ := max 16 (max ((2 * C ^ Δ + 2) ^ 2) (max (Real.exp 2) (B_unif ^ Δ)))
  have hSmin_pos : 0 < S_min := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_max_left 16 _)
  have hSmin_lg_pos : 0 < Real.log (S_min / c_s + 1) :=
    Real.log_pos (by linarith [div_pos hSmin_pos hcs])
  let L_req : ℝ := max (2 * Real.log (S_min / c_s + 1) + 2) 10
  obtain ⟨n₀, hn₀_poly, hn₀_exp⟩ :
      ∃ n₀ : ℕ, 4 * (C_R * Δ₃ + 2) ^ 2 + 3 ≤ n₀ ∧ ⌈Real.exp (L_req ^ 2)⌉₊ + 1 ≤ n₀ :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_triv, hCtriv1, htriv⟩ :=
    diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u} k Δ 1 hk hΔ1 le_rfl
  let C_small : ℝ := ((C_triv * n₀ ^ 2 : ℕ) : ℝ) / (Real.log 2) ^ (1 / (Δ : ℝ)) + 1
  let C_large : ℝ := 2 * ((C_R ^ 2 * Δ₃ * (M * C') ^ 2 : ℕ) : ℝ) * C + 1
  let C_b : ℝ := max C_small C_large
  have hlog2_rpow_pos : 0 < (Real.log 2) ^ (1 / (Δ : ℝ)) :=
    Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨C_b, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun {τ s} hτ1 hs2 T hT hTdeg {V_H} _ H hHdeg hs_lb hHS ↦ ?_⟩
  classical
  have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
  have hlogs_ge_log2 : Real.log 2 ≤ Real.log (s : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hs2)
  have hlogs_pos : 0 < Real.log (s : ℝ) := (Real.log_pos one_lt_two).trans_le hlogs_ge_log2
  have hrhs_nn : 0 ≤ C_b * (τ : ℝ) * (s : ℝ) ^ 2 *
      (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
      (Nat.cast_nonneg τ)) (sq_nonneg _)) (Real.rpow_nonneg (by positivity) _)
  let n : ℕ := Nat.card V_H
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [diagSizeRamseyNumber_eq_zero_of_bot hk (bot_of_card_le_one H hn1), Nat.cast_zero]
    exact hrhs_nn
  · rcases lt_or_ge n n₀ with hn_lt | hn_ge
    · cases nonempty_fintype V_H
      have hn_pos : 1 ≤ Fintype.card V_H := by
        rw [← Nat.card_eq_fintype_card]; omega
      let eV : V_H ≃ Fin (Fintype.card V_H) := Fintype.equivFin V_H
      have hemb_triv : H ⊑ SimpleGraph.pathGraph 1 ⊠
          SimpleGraph.completeGraph (Fin (Fintype.card V_H)) :=
        ⟨⟨⟨fun v ↦ (0, eV v), fun {u v} huv ↦ SimpleGraph.strongProd_adj.mpr
          ⟨fun h ↦ H.ne_of_adj huv (eV.injective (Prod.ext_iff.mp h).2), Or.inl rfl,
            Or.inr (eV.injective.ne (H.ne_of_adj huv))⟩⟩,
          fun u v h ↦ eV.injective (Prod.ext_iff.mp h).2⟩⟩
      have hsr_nat : SimpleGraph.diagSizeRamseyNumber k H ≤ C_triv * n₀ ^ 2 := by
        have h1 := htriv (τ := 1) (s := Fintype.card V_H) le_rfl hn_pos
          (SimpleGraph.pathGraph 1) (SimpleGraph.isTree_pathGraph.mpr one_ne_zero)
          (fun _ ↦ by simp) H hHdeg hemb_triv
        rw [← Nat.card_eq_fintype_card] at h1
        exact h1.trans (by
          simp only [mul_one]
          exact Nat.mul_le_mul_left C_triv (Nat.pow_le_pow_left (by omega : n ≤ n₀) 2))
      have hterm_ge : (Real.log 2) ^ (1 / (Δ : ℝ)) ≤
          (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
        have h1 : (Real.log 2) ^ (1 / (Δ : ℝ)) ≤
            (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
          rw [Real.div_rpow hlogs_pos.le hs_posR.le]
          have hs_rpow_le : (s : ℝ) ^ (1 / (Δ : ℝ)) ≤ (s : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (s : ℝ) 2]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ s))
              (by rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : 1 ≤ 2 * Δ))
          have hdiv_ge1 : 1 ≤ (s : ℝ) ^ 2 / (s : ℝ) ^ (1 / (Δ : ℝ)) :=
            (one_le_div (Real.rpow_pos_of_pos hs_posR _)).mpr hs_rpow_le
          have hlog_mono : (Real.log 2) ^ (1 / (Δ : ℝ)) ≤ (Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
            Real.rpow_le_rpow (Real.log_nonneg (by norm_num)) hlogs_ge_log2 (by positivity)
          calc (Real.log 2) ^ (1 / (Δ : ℝ))
              ≤ ((s : ℝ) ^ 2 / (s : ℝ) ^ (1 / (Δ : ℝ))) *
                  (Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
                (one_mul _).symm.trans_le (mul_le_mul hdiv_ge1 hlog_mono hlog2_rpow_pos.le
                  (by positivity))
            _ = (s : ℝ) ^ 2 * ((Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)) /
                  (s : ℝ) ^ (1 / (Δ : ℝ))) := by ring
        calc (Real.log 2) ^ (1 / (Δ : ℝ))
            ≤ 1 * ((s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ))) := by
              rw [one_mul]; exact h1
          _ ≤ (τ : ℝ) * ((s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hτ1) (by positivity)
          _ = (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by ring
      calc (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤ ((C_triv * n₀ ^ 2 : ℕ) : ℝ) :=
            Nat.cast_le.mpr hsr_nat
        _ ≤ C_small * (Real.log 2) ^ (1 / (Δ : ℝ)) := by
            dsimp [C_small]; rw [add_mul, div_mul_cancel₀ _ hlog2_rpow_pos.ne', one_mul]
            linarith [hlog2_rpow_pos]
        _ ≤ C_b * ((τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ))) :=
            mul_le_mul (le_max_left _ _) hterm_ge hlog2_rpow_pos.le
              (lt_of_lt_of_le (by positivity) (le_max_left _ _)).le
        _ = C_b * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
            ring
    · cases nonempty_fintype V_H
      have hne_VH : Nonempty V_H := by
        rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]; omega
      obtain ⟨τ', R₀, hτ'1, hτ'_τ, hτ'_n_ft, hR₀_deg, hR₀_tw, hH_R₀⟩ :=
        induced_forest_reduction (Δ₃ := Δ₃) hT hTdeg hHS
      have hτ'_n : τ' ≤ n := hτ'_n_ft.trans_eq Nat.card_eq_fintype_card.symm
      have hn3 : 3 ≤ n := (Nat.le_add_left 3 _).trans (hn₀_poly.trans hn_ge)
      have hlog_n_ge : L_req ^ 2 ≤ Real.log (n : ℝ) := by
        have h1 : Real.exp (L_req ^ 2) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr
            ((Nat.le_succ _).trans (hn₀_exp.trans hn_ge)))
        simpa using Real.log_le_log (Real.exp_pos _) h1
      have hsqrt_log_ge : L_req ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have hsq := Real.sqrt_le_sqrt hlog_n_ge
        rwa [Real.sqrt_sq (by positivity : 0 ≤ L_req)] at hsq
      have hs_ge_Smin : S_min ≤ (s : ℝ) := by
        have hL1 : Real.log (S_min / c_s + 1) ≤ Real.sqrt (Real.log (n : ℝ)) :=
          ((by linarith : Real.log (S_min / c_s + 1) ≤
            2 * Real.log (S_min / c_s + 1) + 2).trans (le_max_left _ 10)).trans hsqrt_log_ge
        have hexp := Real.exp_le_exp.mpr hL1
        rw [Real.exp_log (by positivity)] at hexp
        have hmul := mul_le_mul_of_nonneg_left hexp hcs.le
        have heq : c_s * (S_min / c_s + 1) = S_min + c_s := by field_simp
        linarith [hs_lb]
      have hs16 : 16 ≤ (s : ℝ) := (le_max_left 16 _).trans hs_ge_Smin
      have hs1 : 1 ≤ s := by omega
      obtain ⟨hp_pos_raw, hp_lt1_raw⟩ := rpow_log_div_lt_one hΔ1 hC_gt1.le
        (max_le hs16 ((le_max_left _ _).trans ((le_max_right 16 _).trans hs_ge_Smin)))
      obtain ⟨p, hp_val⟩ : ∃ p : unitInterval,
          (p : ℝ) = C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
        ⟨⟨C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)),
          ⟨hp_pos_raw.le, hp_lt1_raw.le⟩⟩, rfl⟩
      have hp_pos : 0 < (p : ℝ) := hp_val ▸ hp_pos_raw
      have hp_lt1 : (p : ℝ) < 1 := hp_val ▸ hp_lt1_raw
      have hp_Δ : (p : ℝ) ^ Δ = C ^ Δ * (Real.log (s : ℝ) / (s : ℝ)) := by
        rw [hp_val]
        have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_pow, ← Real.rpow_natCast ((Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ))) Δ,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel hΔ_ne, Real.rpow_one]
      have hlog_s_ge2 : 2 ≤ Real.log (s : ℝ) := by
        have he2 : Real.exp 2 ≤ (s : ℝ) :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans
            (le_max_right 16 _))).trans hs_ge_Smin
        simpa using Real.log_le_log (Real.exp_pos 2) he2
      have hps_ge_Bunif : B_unif ≤ (p : ℝ) * (s : ℝ) := by
        have hB_ge2 : 2 ≤ B_unif := by dsimp [B_unif]; exact le_add_of_nonneg_left (by positivity)
        have hB_nn : 0 ≤ B_unif := by linarith
        have hB_s : B_unif ^ Δ ≤ (s : ℝ) :=
          ((le_max_right _ _).trans ((le_max_right _ _).trans
            (le_max_right 16 _))).trans hs_ge_Smin
        have hB1 : 1 ≤ B_unif ^ Δ := one_le_pow₀ (by linarith)
        have hs_pow_ge : B_unif ^ Δ ≤ (s : ℝ) ^ (Δ - 1) := by
          have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by linarith
          calc B_unif ^ Δ ≤ (s : ℝ) ^ 1 := by rw [pow_one]; exact hB_s
            _ ≤ (s : ℝ) ^ (Δ - 1) := pow_le_pow_right₀ hs_ge1 (by omega)
        have hpow_le : B_unif ^ Δ ≤ ((p : ℝ) * (s : ℝ)) ^ Δ := by
          rw [mul_pow, hp_Δ]
          have hC_pow1 : 1 ≤ C ^ Δ := one_le_pow₀ hC_gt1.le
          have hs_split : (s : ℝ) ^ Δ = (s : ℝ) * (s : ℝ) ^ (Δ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hΔ1, pow_succ']
          have heq : C ^ Δ * (Real.log (s : ℝ) / (s : ℝ)) * (s : ℝ) ^ Δ =
              (C ^ Δ * Real.log (s : ℝ)) * (s : ℝ) ^ (Δ - 1) := by
            have hs_ne : (s : ℝ) ≠ 0 := hs_posR.ne'
            rw [hs_split]; field_simp
          rw [heq]
          exact (one_mul _).symm.trans_le (mul_le_mul (by nlinarith) hs_pow_ge
            (by positivity) (by positivity))
        exact (pow_le_pow_iff_left₀ hB_nn (by positivity) (by omega : Δ ≠ 0)).mp hpow_le
      have hlog_s_half : Real.sqrt (Real.log (n : ℝ)) / 2 ≤ Real.log (s : ℝ) := by
        have h2 : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) * (1 / c_s + 1) := by
          have hdiv : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) / c_s :=
            (le_div_iff₀ hcs).mpr (by linarith [hs_lb])
          exact hdiv.trans ((le_add_of_nonneg_right hs_posR.le).trans_eq (by ring))
        have hlg := Real.log_le_log (Real.exp_pos _) h2
        rw [Real.log_exp, Real.log_mul hs_posR.ne' (by positivity)] at hlg
        have hS1 : 1 / c_s + 1 ≤ S_min / c_s + 1 := add_le_add_left (div_le_div_of_nonneg_right
          ((by norm_num : (1 : ℝ) ≤ 16).trans (le_max_left 16 _)) hcs.le) 1
        have hlgS := Real.log_le_log (by positivity) hS1
        have hlm : 2 * Real.log (S_min / c_s + 1) + 2 ≤ Real.sqrt (Real.log (n : ℝ)) :=
          (le_max_left _ 10).trans hsqrt_log_ge
        linarith
      have hlogn_le_4logs2 : Real.log (n : ℝ) ≤ 4 * (Real.log (s : ℝ)) ^ 2 := by
        have hsq : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 ≤ (Real.log (s : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlog_s_half 2
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := (by positivity : 0 ≤ L_req ^ 2).trans hlog_n_ge
        have heq : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 = Real.log (n : ℝ) / 4 := by
          rw [div_pow, Real.sq_sqrt hlogn_nn]; norm_num
        linarith
      have hlogs2_le_4s : (Real.log (s : ℝ)) ^ 2 ≤ 4 * (s : ℝ) := by
        have h1 := (div_le_div_iff₀ hs_posR (Real.sqrt_pos.mpr hs_posR)).mp
          (log_div_self_lt_inv_sqrt hs16)
        have h2 : Real.log (s : ℝ) ≤ 2 * Real.sqrt (s : ℝ) :=
          le_of_mul_le_mul_right (h1.trans_eq
            (by rw [mul_assoc, Real.mul_self_sqrt hs_posR.le] :
              (2 * Real.sqrt (s : ℝ)) * Real.sqrt (s : ℝ) = 2 * (s : ℝ)).symm)
            (Real.sqrt_pos.mpr hs_posR)
        calc (Real.log (s : ℝ)) ^ 2 ≤ (2 * Real.sqrt (s : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogs_pos.le h2 2
          _ = 4 * (s : ℝ) := by rw [mul_pow, Real.sq_sqrt hs_posR.le]; ring
      obtain ⟨N_R, R, hNR_ub, hRdeg, _, _, hR_univ, _⟩ := hR_host (τ' * Δ₃)
      obtain ⟨m_blk, hm_blk_eq⟩ : ∃ mb : ℕ, mb = M * (C' * s) := ⟨_, rfl⟩
      have hm_blk1 : 1 ≤ m_blk := hm_blk_eq ▸ Nat.mul_pos hM1 (Nat.mul_pos hC'1 hs1)
      have hs_le_mblk : s ≤ m_blk := by
        rw [hm_blk_eq]
        calc s = 1 * (1 * s) := by ring
          _ ≤ M * (C' * s) := Nat.mul_le_mul hM1 (Nat.mul_le_mul_right s hC'1)
      let V_host := Fin (N_R * m_blk)
      let part : Fin N_R → Finset V_host := blowupHostPart N_R m_blk
      have hpart_disj : Pairwise fun r₁ r₂ : Fin N_R ↦ Disjoint (part r₁) (part r₂) :=
        pairwise_disjoint_blowupHostPart N_R m_blk
      have hpart_card : ∀ r : Fin N_R, #(part r) = m_blk := card_blowupHostPart N_R m_blk
      obtain ⟨Ball_R, hBall_def⟩ : ∃ b : Fin N_R → Finset V_host,
          ∀ r, b r = (insert r (R.neighborFinset r)).biUnion part := ⟨_, fun _ ↦ rfl⟩
      have hBall_bounds : ∀ r : Fin N_R,
          (s : ℝ) ≤ (#(Ball_R r) : ℝ) ∧
            (#(Ball_R r) : ℝ) ≤ (L_cov : ℝ) * (C' : ℝ) * (s : ℝ) := by
        intro r
        let Nbrs : Finset (Fin N_R) := insert r (R.neighborFinset r)
        have hpd : (Nbrs : Set (Fin N_R)).PairwiseDisjoint part :=
          fun x _ y _ hne ↦ hpart_disj hne
        have hcard_eq : #(Ball_R r) = #Nbrs * m_blk := by
          rw [hBall_def r, card_biUnion hpd, sum_congr rfl fun x _ ↦ hpart_card x,
            sum_const, smul_eq_mul]
        have hdeg_r : #(R.neighborFinset r) ≤ C_R := by
          simpa [SimpleGraph.ncard_neighborSet] using hRdeg r
        have hins_ub : #Nbrs ≤ C_R + 1 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right hdeg_r 1)
        have hins_lb : 1 ≤ #Nbrs := card_pos.mpr ⟨r, mem_insert_self r _⟩
        have hlb_nat : s ≤ #(Ball_R r) := by
          rw [hcard_eq]; exact hs_le_mblk.trans (by simpa using Nat.mul_le_mul_right m_blk hins_lb)
        have hub_nat : #(Ball_R r) ≤ L_cov * (C' * s) := by
          rw [hcard_eq, hm_blk_eq]
          change #Nbrs * (M * (C' * s)) ≤ (C_R + 1) * M * (C' * s)
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ hins_ub
        exact ⟨Nat.cast_le.mpr hlb_nat,
          (Nat.cast_le.mpr hub_nat).trans_eq (by push_cast; ring)⟩
      have hp_gt_ball : ∀ (C₀ : ℝ) (r : Fin N_R), 0 < C₀ → C₀ < C →
          C₀ * (Real.log (#(Ball_R r) : ℝ) / (#(Ball_R r) : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) := by
        intro C₀ r hC₀ hC₀_lt
        have hanti := log_div_anti_of_three_le (by linarith : (3 : ℝ) ≤ (s : ℝ))
          (hBall_bounds r).1
        have hdiv_pos : 0 < Real.log (s : ℝ) / (s : ℝ) := div_pos hlogs_pos hs_posR
        have hcov_nn : 0 ≤ Real.log (#(Ball_R r) : ℝ) / (#(Ball_R r) : ℝ) :=
          div_nonneg (Real.log_nonneg (by linarith [(hBall_bounds r).1]))
            (by linarith [(hBall_bounds r).1])
        rw [hp_val]
        calc C₀ * (Real.log (#(Ball_R r) : ℝ) / (#(Ball_R r) : ℝ)) ^ (1 / (Δ : ℝ))
            ≤ C₀ * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hcov_nn hanti (by positivity)) hC₀.le
          _ < C * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
              mul_lt_mul_of_pos_right hC₀_lt (Real.rpow_pos_of_pos hdiv_pos _)
      have hC_cong_lt : C_cong < C := lt_of_le_of_lt (le_max_right C_inh C_cong)
        (lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (le_max_left _ _))
      have hC_inh_lt : C_inh < C := lt_of_le_of_lt (le_max_left C_inh C_cong)
        (lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (le_max_left _ _))
      have hsp_cexp : (24 / c_exp) * Real.log (s : ℝ) ≤ (s : ℝ) * (p : ℝ) ^ (Δ - 2) := by
        have hC_cexp : 24 / c_exp ≤ C ^ Δ :=
          ((le_add_of_nonneg_right zero_le_two).trans (le_max_right _ _)).trans
            (le_self_pow₀ hC_gt1.le (Nat.zero_lt_of_lt hΔ2).ne')
        have hp_mono : (p : ℝ) ^ Δ ≤ (p : ℝ) ^ (Δ - 2) :=
          pow_le_pow_of_le_one hp_pos.le hp_lt1.le (Nat.sub_le Δ 2)
        have hsp_Δ : (s : ℝ) * (p : ℝ) ^ Δ = C ^ Δ * Real.log (s : ℝ) := by
          rw [hp_Δ]; field_simp
        exact (mul_le_mul_of_nonneg_right hC_cexp hlogs_pos.le).trans
          (hsp_Δ.symm.trans_le (mul_le_mul_of_nonneg_left hp_mono hs_posR.le))
      have hNR_n : N_R ≤ (C_R * Δ₃) * n :=
        hNR_ub.trans ((Nat.mul_le_mul_left C_R (Nat.mul_le_mul_right Δ₃ hτ'_n)).trans_eq (by ring))
      obtain ⟨G_raw, hG_raw_unif, hG_balls⟩ := exists_good_blowup_raw_host p R Ball_R
        hn3 hs1 hm_blk1 hs_le_mblk hNR_n (hn₀_poly.trans hn_ge) hlam0 hlam1 hc_exp hp_pos
        ((le_add_of_nonneg_right zero_le_two).trans hps_ge_Bunif) hsp_cexp
        hlogs_pos hlogn_le_4logs2 hlogs2_le_4s (fun r ↦ (hBall_bounds r).1)
        (fun r ↦ hcong_fail (Ball_R r) p
          (hp_gt_ball C_cong r (zero_lt_one.trans hC_cong) hC_cong_lt))
        (fun r ↦ hinh_fail (Ball_R r) (hs1.trans (Nat.cast_le.mp (hBall_bounds r).1)) p
          (hp_gt_ball C_inh r (zero_lt_one.trans hC_inh) hC_inh_lt))
      obtain ⟨OrderedR, hOrderedR_def⟩ : ∃ ord : Finset (Fin N_R × Fin N_R),
          ord = {xy ∈ (Finset.univ : Finset (Fin N_R)) ×ˢ (Finset.univ : Finset (Fin N_R)) |
            R.Adj xy.1 xy.2} := ⟨_, rfl⟩
      let G : SimpleGraph V_host :=
        { Adj := fun u v ↦
            G_raw.Adj u v ∧ R.Adj (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm v).1
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h ↦ R.loopless.irrefl _ h.2⟩ }
      have hG_le_raw : G ≤ G_raw := fun _ _ h ↦ h.1
      have hG_unif : ∀ ⦃x y : Fin N_R⦄, R.Adj x y →
          G.IsBipartiteSparseUniform lam (p : ℝ) (part x) (part y) := fun x y hxy ↦ by
        have hraw_xy := hG_raw_unif hxy
        rw [SimpleGraph.isBipartiteSparseUniform_iff] at hraw_xy ⊢
        intro U hUx W hWy hcU hcW
        have hinter_eq : G.interedges U W = G_raw.interedges U W := by
          ext ⟨u, w⟩; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rcases Rel.mem_interedges_iff.mp h with ⟨hu, hw, hadj⟩
            exact Rel.mem_interedges_iff.mpr ⟨hu, hw, hadj.1⟩
          · rcases Rel.mem_interedges_iff.mp h with ⟨hu, hw, hadj⟩
            refine Rel.mem_interedges_iff.mpr ⟨hu, hw, hadj, ?_⟩
            rw [mem_blowupHostPart.mp (hUx hu), mem_blowupHostPart.mp (hWy hw)]
            exact hxy
        rw [SimpleGraph.edgeDensity_def, hinter_eq, ← SimpleGraph.edgeDensity_def]
        exact hraw_xy U hUx W hWy hcU hcW
      have hG_edges : (G.edgeSet.ncard : ℝ) ≤
          C_large * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
        have hsub_ef : G.edgeFinset ⊆ OrderedR.biUnion (fun xy ↦
            (G.interedges (part xy.1) (part xy.2)).image fun uv ↦ s(uv.1, uv.2)) := by
          intro e he; induction e using Sym2.ind with | _ u v =>
          rcases SimpleGraph.mem_edgeFinset.mp he with ⟨hraw, hRadj⟩
          refine mem_biUnion.mpr ⟨((finProdFinEquiv.symm u).1, (finProdFinEquiv.symm v).1), by
            rw [hOrderedR_def]
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hRadj⟩,
            mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩
          exact Rel.mem_interedges_iff.mpr
            ⟨mem_blowupHostPart.mpr rfl, mem_blowupHostPart.mpr rfl, hraw, hRadj⟩
        have hOrd_ub : #OrderedR ≤ C_R ^ 2 * Δ₃ * τ := by
          have hfib : OrderedR = (Finset.univ : Finset (Fin N_R)).biUnion fun x ↦
              ({x} : Finset (Fin N_R)) ×ˢ R.neighborFinset x := by
            rw [hOrderedR_def]; ext ⟨x, y⟩
            simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton,
              SimpleGraph.mem_neighborFinset]
            exact ⟨fun h ↦ ⟨x, rfl, (mem_filter.mp h).2⟩,
              fun ⟨_, hx, hadj⟩ ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
                hx ▸ hadj⟩⟩
          have hc1 : #OrderedR ≤ N_R * C_R := by
            rw [hfib]
            refine card_biUnion_le.trans ((sum_le_sum fun x _ ↦ ?_).trans
              (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]))
            rw [card_product, card_singleton, one_mul]
            simpa [SimpleGraph.ncard_neighborSet] using hRdeg x
          exact hc1.trans ((Nat.mul_le_mul_right C_R
            (hNR_ub.trans (Nat.mul_le_mul_left C_R (Nat.mul_le_mul_right Δ₃ hτ'_τ)))).trans_eq
              (by ring))
        have hinter_ub : ∀ xy ∈ OrderedR,
            (#(G.interedges (part xy.1) (part xy.2)) : ℝ) ≤ 2 * (p : ℝ) * (m_blk : ℝ) ^ 2 := by
          rintro ⟨x, y⟩ hxy; dsimp only
          rw [hOrderedR_def] at hxy
          have hadj : R.Adj x y := (mem_filter.mp hxy).2
          have hub := (SimpleGraph.isBipartiteSparseUniform_iff.mp (hG_unif hadj)
            (part x) Subset.rfl (part y) Subset.rfl
            (by simpa using mul_le_mul_of_nonneg_right hlam1 (Nat.cast_nonneg #(part x)))
            (by simpa using mul_le_mul_of_nonneg_right hlam1 (Nat.cast_nonneg #(part y)))).2
          have hm_posR : (0 : ℝ) < (m_blk : ℝ) := Nat.cast_pos.mpr hm_blk1
          rw [SimpleGraph.edgeDensity_def, hpart_card x, hpart_card y, Rat.cast_div,
            Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
            div_le_iff₀ (mul_pos hm_posR hm_posR)] at hub
          calc (#(G.interedges (part x) (part y)) : ℝ)
              ≤ (1 + lam) * (p : ℝ) * ((m_blk : ℝ) * (m_blk : ℝ)) := hub
            _ ≤ 2 * (p : ℝ) * (m_blk : ℝ) ^ 2 := by
                have h2lam : 1 + lam ≤ 2 := by linarith only [hlam1]
                calc (1 + lam) * (p : ℝ) * ((m_blk : ℝ) * (m_blk : ℝ))
                    ≤ 2 * (p : ℝ) * ((m_blk : ℝ) * (m_blk : ℝ)) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2lam hp_pos.le)
                        (mul_nonneg hm_posR.le hm_posR.le)
                  _ = 2 * (p : ℝ) * (m_blk : ℝ) ^ 2 := by ring
        have hef_R : (#G.edgeFinset : ℝ) ≤ (#OrderedR : ℝ) * (2 * (p : ℝ) * (m_blk : ℝ) ^ 2) := by
          have hnat : #G.edgeFinset ≤ ∑ xy ∈ OrderedR, #(G.interedges (part xy.1) (part xy.2)) :=
            (card_le_card hsub_ef).trans (card_biUnion_le.trans
              (sum_le_sum fun _ _ ↦ card_image_le))
          calc (#G.edgeFinset : ℝ)
              ≤ ∑ xy ∈ OrderedR, (#(G.interedges (part xy.1) (part xy.2)) : ℝ) := by
                exact_mod_cast hnat
            _ ≤ ∑ _xy ∈ OrderedR, 2 * (p : ℝ) * (m_blk : ℝ) ^ 2 := sum_le_sum hinter_ub
            _ = (#OrderedR : ℝ) * (2 * (p : ℝ) * (m_blk : ℝ) ^ 2) := by
                rw [sum_const, nsmul_eq_mul]
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
        calc (#G.edgeFinset : ℝ)
            ≤ ((C_R ^ 2 * Δ₃ * τ : ℕ) : ℝ) * (2 * (p : ℝ) * (m_blk : ℝ) ^ 2) :=
              hef_R.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hOrd_ub)
                (mul_nonneg (mul_nonneg zero_le_two hp_pos.le) (sq_nonneg _)))
          _ = (2 * ((C_R ^ 2 * Δ₃ * (M * C') ^ 2 : ℕ) : ℝ) * C) * (τ : ℝ) * (s : ℝ) ^ 2 *
                (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
              rw [hp_val, hm_blk_eq]; push_cast; ring
          _ ≤ C_large * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (by dsimp [C_large]; exact le_add_of_nonneg_right zero_le_one)
                  (Nat.cast_nonneg τ)) (sq_nonneg _))
                (Real.rpow_nonneg (by positivity) _)
      have hG_ramsey : G.IsEdgeRamsey (fun _ : Fin k ↦ H) := by
        rw [SimpleGraph.isEdgeRamsey_iff]
        intro C_G
        have hN₀_le : N₀ ≤ M * (C' * s) :=
          hC'_N₀.trans ((Nat.le_mul_of_pos_right C' hs1).trans (Nat.le_mul_of_pos_left _ hM1))
        obtain ⟨φ, U, hU_sub, hU_card, _, _, hU_ld⟩ :=
          hget_reg R hRdeg G part hpart_disj hN₀_le
            (fun r ↦ (hpart_card r).trans hm_blk_eq) hp_pos hp_lt1.le hG_unif C_G
        obtain ⟨col, hcol_univ⟩ := hR_univ φ
        let J := R₀ ⊠ SimpleGraph.completeGraph (Fin Δ₃)
        have hJ_card : Nat.card (Fin τ' × Fin Δ₃) ≤ τ' * Δ₃ := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        obtain ⟨f_R⟩ := hcol_univ J hJ_card
          (fun a ↦ ncard_neighborSet_strongProd_completeGraph_le hR₀_deg a) hR₀_tw
        let F_col : SimpleGraph V_host := C_G.labelGraph col
        let F_part : Fin τ' × Fin Δ₃ → Finset V_host := fun a ↦ U (f_R a)
        have hF_disj : Pairwise fun a b ↦ Disjoint (F_part a) (F_part b) :=
          fun a b hne ↦ Disjoint.mono (hU_sub (f_R a)) (hU_sub (f_R b))
            (hpart_disj (f_R.injective.ne hne))
        have hF_ld : ∀ ⦃a b : Fin τ' × Fin Δ₃⦄, J.Adj a b →
            F_col.IsLowerDensePair (ε_seq 0) ρ (p : ℝ) (F_part a) (F_part b) := fun a b hab ↦ by
          have hφ_adj := (SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp (f_R.toHom.map_adj hab)
          have hcol : φ.get (f_R.toHom a) (f_R.toHom b) hφ_adj.1 = col := hφ_adj.2
          have hld := hU_ld hφ_adj.1
          change (C_G.labelGraph (φ.get (f_R.toHom a) (f_R.toHom b) hφ_adj.1)).IsLowerDensePair
            (ε_seq 0) ρ (p : ℝ) (F_part a) (F_part b) at hld
          rwa [hcol] at hld
        let c₀ : Fin Δ₃ := ⟨0, hΔ₃1⟩
        let Cover : Fin τ' → Finset V_host := fun u ↦ Ball_R (f_R (u, c₀))
        have hCover_sub : ∀ (u u' : Fin τ'), (u' = u ∨ R₀.Adj u u') →
            ∀ c : Fin Δ₃, F_part (u', c) ⊆ Cover u := fun u u' hu' c ↦ by
          refine (hU_sub (f_R (u', c))).trans
            ((subset_biUnion_of_mem part ?_).trans_eq (hBall_def (f_R (u, c₀))).symm)
          by_cases heq_ac : (u', c) = (u, c₀)
          · rw [heq_ac]; exact mem_insert_self _ _
          · have hJ_adj : J.Adj (u, c₀) (u', c) := by
              refine SimpleGraph.strongProd_adj.mpr ⟨Ne.symm heq_ac, ?_, ?_⟩
              · exact hu'.imp Eq.symm id
              · by_cases hcc : c₀ = c
                · exact Or.inl hcc
                · exact Or.inr (by simpa using hcc)
            have hR_adj := ((SimpleGraph.EdgeLabeling.labelGraph_adj _ _).mp
              (f_R.toHom.map_adj hJ_adj)).1
            exact mem_insert_of_mem ((R.mem_neighborFinset _ _).mpr hR_adj)
        refine ⟨col, isContained_of_krss_regular_blowup hΔ1 hs1 hC'1 hL1 hρ₀ hρ₁ hp_pos hp_lt1.le
          ε_seq hε0 hmono hε_top (fun _ ↦ ⟨hη₀, hε_η⟩) hC'_large R₀ H hHdeg hH_R₀
          G_raw F_col (C_G.labelGraph_le.trans hG_le_raw) F_part hF_disj
          (fun a ↦ hU_card (f_R a)) hF_ld Cover hCover_sub
          (fun u ↦ (hBall_bounds (f_R (u, c₀))).2)
          (fun u ↦ (hG_balls (f_R (u, c₀))).1)
          (fun _ u ↦ (hG_balls (f_R (u, c₀))).2)⟩
      exact ((Nat.cast_le.mpr (SimpleGraph.diagSizeRamseyNumber_le_ncard_edgeSet
        hG_ramsey)).trans hG_edges).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Nat.cast_nonneg τ)) (sq_nonneg _)) (Real.rpow_nonneg (by positivity) _))

/-- **Lemma 3.6 (`\label{lem:blowupsizeramsey}`, `main.tex:574–576, 612–631`)**: for all positive
integers `k, Δ`, every `d : ℕ`, and every `c_s > 0`, there exists `C_b > 0` such that for every
`1 ≤ τ`, `2 ≤ s`, every tree `T : SimpleGraph (Fin τ)` of maximum degree at most `d`, and every
finite graph `H` of maximum degree at most `Δ` contained in `T ⊠ K_s` with
`c_s * exp(√(log n)) ≤ s` (`n = Nat.card V_H`),
`(diagSizeRamseyNumber k H : ℝ) ≤ C_b * τ * s ^ 2 * (log s / s) ^ (1 / Δ)`. -/
theorem diagSizeRamseyNumber_le_blowup.{u}
    {k Δ : ℕ} (d : ℕ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) {c_s : ℝ} (hcs : 0 < c_s) :
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 2 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
          (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
          c_s * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (s : ℝ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
            C_b * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
  by_cases hΔ2 : 2 ≤ Δ
  · exact diagSizeRamseyNumber_le_blowup_ge_two.{u} d hk hΔ2 hcs
  · have hΔ_eq1 : Δ = 1 := by omega
    subst hΔ_eq1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨(k : ℝ) / Real.log 2 + 1, by positivity,
      fun {τ s} _ hs2 T _ _ {V_H} _ H hHdeg _ hHS ↦ ?_⟩
    have hsr : SimpleGraph.diagSizeRamseyNumber k H ≤ k * Nat.card V_H :=
      SimpleGraph.diagSizeRamseyNumber_le_mul_of_maxDegree_one hk H hHdeg
    have hn_le : Nat.card V_H ≤ τ * s := card_le_mul_of_isContained_strongProd hHS
    have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hs2)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    have hts : (τ : ℝ) * (s : ℝ) ≤ (1 / Real.log 2) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (s : ℝ) :=
        (one_le_div hlog2_pos).mpr hlogs_ge |>.trans_eq (by ring)
      calc (τ : ℝ) * (s : ℝ) = ((τ : ℝ) * (s : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((τ : ℝ) * (s : ℝ)) * ((1 / Real.log 2) * Real.log (s : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / Real.log 2) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ)) := by ring
    have hrhs_eq : ((k : ℝ) / Real.log 2 + 1) * (τ : ℝ) * (s : ℝ) ^ 2 *
        (Real.log (s : ℝ) / (s : ℝ)) =
        ((k : ℝ) / Real.log 2 + 1) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ)) := by
      field_simp
    rw [hrhs_eq]
    calc (SimpleGraph.diagSizeRamseyNumber k H : ℝ)
        ≤ (k : ℝ) * ((τ : ℝ) * (s : ℝ)) := by
          exact_mod_cast hsr.trans (Nat.mul_le_mul_left k hn_le)
      _ ≤ (k : ℝ) * ((1 / Real.log 2) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg k)
      _ = ((k : ℝ) / Real.log 2) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ)) := by ring
      _ ≤ ((k : ℝ) / Real.log 2 + 1) * ((τ : ℝ) * (s : ℝ) * Real.log (s : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Asymptotic `n ≥ n₀` formulation of **Lemma 3.6** without an
explicit `2 ≤ s` assumption (`2 ≤ s` is implied by `c_s * exp(√(log n)) ≤ s` for `n ≥ n₀`). -/
theorem diagSizeRamseyNumber_le_blowup_large_n.{u}
    {k Δ : ℕ} (d : ℕ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) {c_s : ℝ} (hcs : 0 < c_s) :
    ∃ (C_b : ℝ) (n₀ : ℕ), 0 < C_b ∧ 2 ≤ n₀ ∧
      ∀ {τ s : ℕ}, 1 ≤ τ →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
          n₀ ≤ Nat.card V_H →
          (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
          c_s * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (s : ℝ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
            C_b * (τ : ℝ) * (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
  obtain ⟨C_b, hCb, hmain⟩ := diagSizeRamseyNumber_le_blowup.{u} d hk hΔ hcs
  let L₀ : ℝ := max (Real.log (2 / c_s + 1)) 1
  let n₀ : ℕ := max 2 (⌈Real.exp (L₀ ^ 2)⌉₊ + 1)
  refine ⟨C_b, n₀, hCb, le_max_left 2 _,
    fun {τ s} hτ T hT hTdeg {V_H} _ H hn₀ hHdeg hs_lb hHS ↦ ?_⟩
  have hlog_ge : L₀ ^ 2 ≤ Real.log (Nat.card V_H : ℝ) := by
    have h1 : Real.exp (L₀ ^ 2) ≤ (Nat.card V_H : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right 2 _).trans hn₀)))
    simpa using Real.log_le_log (Real.exp_pos _) h1
  have hsqrt_ge : Real.log (2 / c_s + 1) ≤ Real.sqrt (Real.log (Nat.card V_H : ℝ)) := by
    have hsq := Real.sqrt_le_sqrt hlog_ge
    rw [Real.sqrt_sq (by positivity : 0 ≤ L₀)] at hsq
    exact (le_max_left _ 1).trans hsq
  have hs2 : 2 ≤ s := by
    have hexp := Real.exp_le_exp.mpr hsqrt_ge
    rw [Real.exp_log (by positivity)] at hexp
    have hm := mul_le_mul_of_nonneg_left hexp hcs.le
    have heq : c_s * (2 / c_s + 1) = 2 + c_s := by field_simp
    exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hs_lb])
  exact hmain hτ hs2 T hT hTdeg H hHdeg hs_lb hHS

/-- Clamped `max 1 (Real.log s)` formulation of **Lemma 3.6**
holding for all `1 ≤ s` and `1 ≤ τ`. -/
theorem diagSizeRamseyNumber_le_blowup_max_one_log.{u}
    {k Δ d : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) {c_s : ℝ} (hcs : 0 < c_s) :
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 1 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H),
          (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
          c_s * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (s : ℝ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
            C_b * (τ : ℝ) * (s : ℝ) ^ 2 *
              (max 1 (Real.log (s : ℝ)) / (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
  obtain ⟨C_b, hCb, hmain⟩ := diagSizeRamseyNumber_le_blowup.{u} d hk hΔ hcs
  obtain ⟨C_e, hCe, hsmall⟩ :=
    diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u} k Δ d hk hΔ hd
  refine ⟨max C_b (C_e : ℝ), lt_of_lt_of_le hCb (le_max_left _ _),
    fun {τ s} hτ hs1 T hT hTdeg {V_H} _ H hHdeg hs_lb hHS ↦ ?_⟩
  rcases eq_or_lt_of_le hs1 with rfl | hs2
  · simp only [Nat.cast_one, Real.log_one, max_eq_left zero_le_one, div_one, Real.one_rpow,
      one_pow, mul_one]
    have h1 := hsmall hτ le_rfl T hT hTdeg H hHdeg hHS
    exact (Nat.cast_le (α := ℝ).mpr h1).trans (by
      push_cast; rw [mul_one]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg τ))
  · exact (hmain hτ hs2 T hT hTdeg H hHdeg hs_lb hHS).trans (by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Nat.cast_nonneg τ)) (sq_nonneg _)) ?_
        (Real.rpow_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hs1)) (by positivity)) _)
        (by positivity)
      exact Real.rpow_le_rpow
        (div_nonneg (Real.log_nonneg (by exact_mod_cast hs1)) (by positivity))
        (div_le_div_of_nonneg_right (le_max_right 1 _) (by positivity)) (by positivity))

/-! ### 3. Theorem 1.1 (`\label{thm:main-treewidth}`, `main.tex:306–312, 578–583`) -/

/-- **Theorem 1.1, Part 1 (`\label{thm:main-treewidth}`, `main.tex:309, 579–580`)**: for every
`1 ≤ k` and every `Δ : ℕ`, there exists `C > 0` such that every finite graph `H` of maximum degree
at most `Δ` and treewidth at most `t` satisfies
`(diagSizeRamseyNumber k H : ℝ) ≤ C * n * t * log n` (`n = Nat.card V_H`). -/
theorem diagSizeRamseyNumber_le_mul_treewidth_mul_log.{u}
    {k : ℕ} (hk : 1 ≤ k) (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H) (t : ℕ),
        (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
        H.treewidth ≤ t →
        (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
          C * (Nat.card V_H : ℝ) * (t : ℝ) * Real.log (Nat.card V_H : ℝ) := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    refine ⟨1, one_pos, fun {V_H} _ H t hdeg _ ↦ ?_⟩
    rw [diagSizeRamseyNumber_eq_zero_of_bot hk (bot_of_ncard_neighborSet_zero H hdeg),
      Nat.cast_zero]
    rcases Nat.eq_zero_or_pos (Nat.card V_H) with hc0 | hc1
    · simp [hc0]
    · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg t))
        (Real.log_nonneg (by exact_mod_cast hc1))
  · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
    obtain ⟨d, _, c₂, C_v, hd1, _, hc₁_pos, hc12, hCv_pos, hprod⟩ :=
      exists_tree_strongProd_of_treewidth_le Δ hΔ1
    have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc12
    obtain ⟨C_e, hCe, hsmall⟩ :=
      diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u} k Δ d hk hΔ1 hd1
    let C : ℝ := (C_e : ℝ) * C_v * c₂ * (1 / Real.log 2 + 1)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨C, by positivity, fun {V_H} _ H t hdeg htw ↦ ?_⟩
    let n : ℕ := Nat.card V_H
    rcases le_or_gt n 1 with hn1 | hn2
    · rw [diagSizeRamseyNumber_eq_zero_of_bot hk (bot_of_card_le_one H hn1), Nat.cast_zero]
      rcases Nat.eq_zero_or_pos n with hc0 | hc1
      · simp [n, hc0]
      · exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg t))
          (Real.log_nonneg (by exact_mod_cast hc1))
    · rcases Nat.eq_zero_or_pos t with rfl | ht1
      · have hbot : H = ⊥ := H.treewidth_eq_zero_iff.mp (Nat.le_zero.mp htw)
        rw [diagSizeRamseyNumber_eq_zero_of_bot hk hbot]; simp
      · cases nonempty_fintype V_H
        have hne : Nonempty V_H := by
          rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]; omega
        obtain ⟨m, s, T, _, hm1, hs1, _, hT_tree, _, _, hT_nc, _, hs_hi, hm_le, hH_emb⟩ :=
          hprod H t hdeg htw
        rw [← Nat.card_eq_fintype_card] at hs_hi hm_le
        have hsr := hsmall hm1 hs1 T hT_tree hT_nc H hdeg hH_emb
        have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
        have htlog_ge : Real.log 2 ≤ (t : ℝ) * Real.log (n : ℝ) := by
          calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
            _ ≤ (t : ℝ) * Real.log (n : ℝ) :=
                mul_le_mul (by exact_mod_cast ht1) hlogn_ge hlog2_pos.le (Nat.cast_nonneg t)
        have hmax_le : max 1 ((t : ℝ) * Real.log (n : ℝ)) ≤
            (1 / Real.log 2 + 1) * ((t : ℝ) * Real.log (n : ℝ)) := by
          refine max_le ?_ (le_mul_of_one_le_left (by positivity)
            (le_add_of_nonneg_left (by positivity)))
          have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * ((t : ℝ) * Real.log (n : ℝ)) :=
            ((one_le_div hlog2_pos).mpr htlog_ge).trans_eq (by ring)
          linarith [show 0 ≤ (t : ℝ) * Real.log (n : ℝ) by positivity]
        have hs_ub : (s : ℝ) ≤ c₂ * (1 / Real.log 2 + 1) * ((t : ℝ) * Real.log (n : ℝ)) :=
          hs_hi.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hmax_le)
            hc₂_pos.le).trans_eq (by ring))
        have hms_ub : (m : ℝ) * (s : ℝ) ≤ C_v * (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg s)).trans_eq
            (by have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; rfl)
        calc (SimpleGraph.diagSizeRamseyNumber k H : ℝ)
            ≤ (C_e : ℝ) * ((m : ℝ) * (s : ℝ)) * (s : ℝ) := by
              exact (Nat.cast_le.mpr hsr).trans_eq (by push_cast; ring)
          _ ≤ (C_e : ℝ) * (C_v * (n : ℝ)) *
                (c₂ * (1 / Real.log 2 + 1) * ((t : ℝ) * Real.log (n : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hms_ub (Nat.cast_nonneg C_e)) hs_ub
                (Nat.cast_nonneg s) (by positivity)
          _ = C * (n : ℝ) * (t : ℝ) * Real.log (n : ℝ) := by dsimp [C]; ring

/-- **Theorem 1.1, Part 2 (`\label{thm:main-treewidth}`, `main.tex:310, 582–583`)** with sharp
`Real.log n` factor: for all `1 ≤ k`, `1 ≤ Δ`, and `c_t > 0`, there exists `C > 0` such that for
every finite graph `H` on `n = Nat.card V_H` vertices of maximum degree at most `Δ` and treewidth at
most `t` with `c_t * exp(√(log n)) ≤ t`,
`(diagSizeRamseyNumber k H : ℝ) ≤ C * n * t ^ (1 - 1 / Δ) * log n`. -/
theorem diagSizeRamseyNumber_le_treewidth_subexponential.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) {c_t : ℝ} (hct : 0 < c_t) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H) (t : ℕ),
        (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
        H.treewidth ≤ t →
        c_t * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (t : ℝ) →
        (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
          C * (Nat.card V_H : ℝ) * ((t : ℝ) ^ (1 - 1 / (Δ : ℝ))) *
            Real.log (Nat.card V_H : ℝ) := by
  obtain ⟨d, c₁, c₂, C_v, hd1, _, hc₁_pos, hc12, hCv_pos, hprod⟩ :=
    exists_tree_strongProd_of_treewidth_le Δ hΔ
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos hc12
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c_s : ℝ := c₁ * min (1 / 4) (c_t * Real.log 2)
  have hcs_pos : 0 < c_s := mul_pos hc₁_pos (lt_min (by norm_num) (mul_pos hct hlog2_pos))
  obtain ⟨C_b, hCb, hblow⟩ := diagSizeRamseyNumber_le_blowup_max_one_log.{u} hk hΔ hd1 hcs_pos
  let K_s : ℝ := c₂ * (1 / Real.log 2 + 1)
  let K_log : ℝ := 1 / Real.log 2 + 1
  let C : ℝ := C_b * C_v * K_s ^ (1 - 1 / (Δ : ℝ)) * K_log ^ (1 / (Δ : ℝ))
  have hexp_nn : 0 ≤ 1 - 1 / (Δ : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity))
  have hC_pos : 0 < C := by dsimp [C, K_s, K_log]; positivity
  refine ⟨C, hC_pos, fun {V_H} _ H t hdeg htw ht_lb ↦ ?_⟩
  let n : ℕ := Nat.card V_H
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [diagSizeRamseyNumber_eq_zero_of_bot hk (bot_of_card_le_one H hn1), Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Nat.cast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg t) _)) (log_natCast_nonneg n)
  cases nonempty_fintype V_H
  have hne : Nonempty V_H := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨m, s, T, _, hm1, hs1, hs_le_ft, hT_tree, _, _, hT_nc, hs_lo, hs_hi, hm_le, hH_emb⟩ :=
    hprod H t hdeg htw
  rw [← Nat.card_eq_fintype_card] at hs_le_ft hs_lo hs_hi hm_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := (mul_pos hct (Real.exp_pos _)).trans_le ht_lb
  have ht1 : 1 ≤ t := Nat.cast_pos.mp ht_pos
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  have hn_ge_quarter_exp : (1 / 4) * Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (n : ℝ) := by
    rcases le_or_gt (Real.log (n : ℝ)) 1 with hle1 | hgt1
    · have hexp_le : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr ((Real.sqrt_le_sqrt hle1).trans_eq Real.sqrt_one)
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    · have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hgt1.le)
          (Real.sqrt_nonneg (Real.log (n : ℝ)))
        rwa [mul_one, Real.mul_self_sqrt hlogn_pos.le] at h1
      have hexp_le : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (n : ℝ) :=
        (Real.exp_le_exp.mpr hsqrt_le).trans_eq (Real.exp_log (by positivity))
      linarith [Real.exp_pos (Real.sqrt (Real.log (n : ℝ)))]
  have hs_cs : c_s * Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) := by
    have hmin_ge : min (1 / 4) (c_t * Real.log 2) * Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤
        min (n : ℝ) (max 1 ((t : ℝ) * Real.log (n : ℝ))) :=
      le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
        hn_ge_quarter_exp) (((mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.exp_pos _).le).trans (by
            calc (c_t * Real.log 2) * Real.exp (Real.sqrt (Real.log (n : ℝ)))
                = (c_t * Real.exp (Real.sqrt (Real.log (n : ℝ)))) * Real.log 2 := by ring
              _ ≤ (t : ℝ) * Real.log (n : ℝ) :=
                  mul_le_mul ht_lb hlogn_ge hlog2_pos.le ht_pos.le)).trans (le_max_right 1 _))
    exact (by dsimp [c_s]; ring : c_s * Real.exp (Real.sqrt (Real.log (n : ℝ))) =
      c₁ * (min (1 / 4) (c_t * Real.log 2) * Real.exp (Real.sqrt (Real.log (n : ℝ))))).trans_le
        ((mul_le_mul_of_nonneg_left hmin_ge hc₁_pos.le).trans hs_lo)
  have hsr := hblow hm1 hs1 T hT_tree hT_nc H hdeg hs_cs hH_emb
  have hms_ub : (m : ℝ) * (s : ℝ) ≤ C_v * (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg s)).trans_eq
      (by have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; rfl)
  have htlog_ge : Real.log 2 ≤ (t : ℝ) * Real.log (n : ℝ) :=
    (one_mul _).symm.trans_le (mul_le_mul (by exact_mod_cast ht1) hlogn_ge hlog2_pos.le ht_pos.le)
  have hs_ub : (s : ℝ) ≤ K_s * ((t : ℝ) * Real.log (n : ℝ)) := by
    have hmax_le : max 1 ((t : ℝ) * Real.log (n : ℝ)) ≤
        (1 / Real.log 2 + 1) * ((t : ℝ) * Real.log (n : ℝ)) := by
      refine max_le ?_ (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (by positivity)))
      have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * ((t : ℝ) * Real.log (n : ℝ)) :=
        ((one_le_div hlog2_pos).mpr htlog_ge).trans_eq (by ring)
      linarith [show 0 ≤ (t : ℝ) * Real.log (n : ℝ) by positivity]
    exact hs_hi.trans ((mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hmax_le)
      hc₂_pos.le).trans_eq (by dsimp [K_s]; ring))
  have hmaxlog_le : max 1 (Real.log (s : ℝ)) ≤ K_log * Real.log (n : ℝ) := by
    have hlogs_le : Real.log (s : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hs_le_ft)
    refine max_le ?_ (hlogs_le.trans (le_mul_of_one_le_left hlogn_pos.le
      (by dsimp [K_log]; exact le_add_of_nonneg_left (by positivity))))
    have h1 : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) :=
      ((one_le_div hlog2_pos).mpr hlogn_ge).trans_eq (by ring)
    dsimp [K_log]; linarith
  have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
  have hfactor_eq : (m : ℝ) * (s : ℝ) ^ 2 *
      (max 1 (Real.log (s : ℝ)) / (s : ℝ)) ^ (1 / (Δ : ℝ)) =
      ((m : ℝ) * (s : ℝ)) * (s : ℝ) ^ (1 - 1 / (Δ : ℝ)) *
        (max 1 (Real.log (s : ℝ))) ^ (1 / (Δ : ℝ)) := by
    rw [Real.div_rpow (by positivity) hs_posR.le, Real.rpow_sub hs_posR, Real.rpow_one]
    have hs_rpow_ne : (s : ℝ) ^ (1 / (Δ : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs_posR _).ne'
    field_simp
  have hs_rpow_ub : (s : ℝ) ^ (1 - 1 / (Δ : ℝ)) ≤
      K_s ^ (1 - 1 / (Δ : ℝ)) * (t : ℝ) ^ (1 - 1 / (Δ : ℝ)) *
        (Real.log (n : ℝ)) ^ (1 - 1 / (Δ : ℝ)) := by
    refine (Real.rpow_le_rpow hs_posR.le hs_ub hexp_nn).trans_eq ?_
    rw [Real.mul_rpow (by dsimp [K_s]; positivity) (by positivity),
      Real.mul_rpow ht_pos.le hlogn_pos.le, mul_assoc]
  have hlog_rpow_ub : (max 1 (Real.log (s : ℝ))) ^ (1 / (Δ : ℝ)) ≤
      K_log ^ (1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
    (Real.rpow_le_rpow (by positivity) hmaxlog_le (by positivity)).trans_eq
      (Real.mul_rpow (by dsimp [K_log]; positivity) hlogn_pos.le)
  have hlog_comb : (Real.log (n : ℝ)) ^ (1 - 1 / (Δ : ℝ)) *
      (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) = Real.log (n : ℝ) := by
    rw [← Real.rpow_add hlogn_pos, sub_add_cancel, Real.rpow_one]
  refine hsr.trans ?_
  rw [show C_b * (m : ℝ) * (s : ℝ) ^ 2 * (max 1 (Real.log (s : ℝ)) / (s : ℝ)) ^ (1 / (Δ : ℝ)) =
      C_b * ((m : ℝ) * (s : ℝ) ^ 2 * (max 1 (Real.log (s : ℝ)) / (s : ℝ)) ^ (1 / (Δ : ℝ))) by
      ring, hfactor_eq]
  calc C_b * (((m : ℝ) * (s : ℝ)) * (s : ℝ) ^ (1 - 1 / (Δ : ℝ)) *
          (max 1 (Real.log (s : ℝ))) ^ (1 / (Δ : ℝ)))
      ≤ C_b * ((C_v * (n : ℝ)) *
          (K_s ^ (1 - 1 / (Δ : ℝ)) * (t : ℝ) ^ (1 - 1 / (Δ : ℝ)) *
            (Real.log (n : ℝ)) ^ (1 - 1 / (Δ : ℝ))) *
          (K_log ^ (1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hms_ub hs_rpow_ub
          (by positivity) (by positivity)) hlog_rpow_ub (by positivity) (by positivity)) hCb.le
    _ = C * (n : ℝ) * ((t : ℝ) ^ (1 - 1 / (Δ : ℝ))) *
          ((Real.log (n : ℝ)) ^ (1 - 1 / (Δ : ℝ)) * (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))) := by
        dsimp [C]; ring
    _ = C * (n : ℝ) * ((t : ℝ) ^ (1 - 1 / (Δ : ℝ))) * Real.log (n : ℝ) := by rw [hlog_comb]

/-- `\tilde{O}(n t^{1 - 1/\Delta})` existential polylog formulation of **Theorem 1.1, Part 2
(`\label{thm:main-treewidth}`, `main.tex:310`)**, matching Footnote 1 verbatim (`O(f(n)(log n)^C)`
for an absolute constant `C_log > 0`, here `C_log = 1`). -/
theorem diagSizeRamseyNumber_tildeO_treewidth.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) {c_t : ℝ} (hct : 0 < c_t) :
    ∃ C C_log : ℝ, 0 < C ∧ 0 < C_log ∧
      ∀ {V_H : Type u} [Finite V_H] (H : SimpleGraph V_H) (t : ℕ),
        (∀ v : V_H, (H.neighborSet v).ncard ≤ Δ) →
        H.treewidth ≤ t →
        c_t * Real.exp (Real.sqrt (Real.log (Nat.card V_H : ℝ))) ≤ (t : ℝ) →
        (SimpleGraph.diagSizeRamseyNumber k H : ℝ) ≤
          C * (Nat.card V_H : ℝ) * ((t : ℝ) ^ (1 - 1 / (Δ : ℝ))) *
            (Real.log (Nat.card V_H : ℝ)) ^ C_log := by
  obtain ⟨C, hC, hmain⟩ := diagSizeRamseyNumber_le_treewidth_subexponential.{u} hk hΔ hct
  refine ⟨C, 1, hC, one_pos, fun {V_H} _ H t hdeg htw htlb ↦ ?_⟩
  rw [Real.rpow_one]; exact hmain H t hdeg htw htlb

/-! ### 4. Theorem 1.2 (`\label{thm:main}`, `main.tex:327–329`) & Planar Graphs (`main.tex:331`) -/

/-- **Theorem 1.2 (`\label{thm:main}`, `main.tex:327–329`)** with sharp `(log n)^(1 / Δ)` factor:
for every `1 ≤ k`, `1 ≤ Δ`, and proper minor-closed graph class `P`, there exists `C > 0` such that
every finite graph `G` in `P` on `n = Nat.card V_G` vertices of maximum degree at most `Δ` satisfies
`(diagSizeRamseyNumber k G : ℝ) ≤ C * n ^ (3 / 2 - 1 / (2 * Δ)) * (log n) ^ (1 / Δ)`. -/
theorem diagSizeRamseyNumber_le_minorClosed_sharp.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : SimpleGraph.IsMinorClosedPred P)
    (hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V_G : Type u} [Finite V_G] (G : SimpleGraph V_G),
        P G →
        (∀ v : V_G, (G.neighborSet v).ncard ≤ Δ) →
        (SimpleGraph.diagSizeRamseyNumber k G : ℝ) ≤
          C * (Nat.card V_G : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (Nat.card V_G : ℝ)) ^ (1 / (Δ : ℝ)) := by
  obtain ⟨d, c, hd1, hc_pos, hcor⟩ :=
    exists_tree_strongProd_of_isMinorClosedPred.{u} hΔ hP hproper
  obtain ⟨C_b, hCb, hblow⟩ := diagSizeRamseyNumber_le_blowup.{u} d hk hΔ one_pos
  obtain ⟨C_e, hCe, hsmall⟩ :=
    diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u} k Δ d hk hΔ hd1
  let N_cut : ℕ := ⌈Real.exp 16⌉₊ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_rpow_pos : 0 < (Real.log 2) ^ (1 / (Δ : ℝ)) := Real.rpow_pos_of_pos hlog2_pos _
  let C₁ : ℝ := (C_e : ℝ) * c * (N_cut : ℝ) ^ 3 / (Real.log 2) ^ (1 / (Δ : ℝ)) + 1
  let C₂ : ℝ := (C_e : ℝ) * c / (Real.log 2) ^ (1 / (Δ : ℝ)) + 1
  let C₃ : ℝ := C_b * c * c ^ (2 - 1 / (Δ : ℝ)) + 1
  let C : ℝ := max C₁ (max C₂ C₃)
  have hexp_ge1 : (1 : ℝ) ≤ (3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ)) := by
    have h1 : 1 / (2 * (Δ : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by have h : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ; linarith)
    linarith
  have hexp2_pos : 0 ≤ 2 - 1 / (Δ : ℝ) := by
    have h1 : 1 / (Δ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hΔ) (by positivity)
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C₁]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {V_G} _ G hPG hdeg ↦ ?_⟩
  let n : ℕ := Nat.card V_G
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [diagSizeRamseyNumber_eq_zero_of_bot hk (bot_of_card_le_one G hn1), Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (Real.rpow_nonneg (log_natCast_nonneg n) _)
  cases nonempty_fintype V_G
  have hne : Nonempty V_G := by
    rw [← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨m, s, T, _, hm1, hs1, hs_le_ft, hT_tree, _, _, hT_nc, hs_ub, hm_ub, hG_emb⟩ :=
    hcor G hPG hdeg
  rw [← Nat.card_eq_fintype_card] at hs_le_ft hs_ub hm_ub
  have hn_posR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlogn_rpow_ge : (Real.log 2) ^ (1 / (Δ : ℝ)) ≤ (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
    Real.rpow_le_rpow hlog2_pos.le hlogn_ge (by positivity)
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) :=
    (Real.rpow_one (n : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hn_ge1R hexp_ge1)
  by_cases hs_big : max 2 (Real.exp (Real.sqrt (Real.log (n : ℝ)))) ≤ (s : ℝ)
  · have hs2 : 2 ≤ s := Nat.cast_le (α := ℝ).mp ((le_max_left 2 _).trans hs_big)
    have hs_exp : 1 * Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (s : ℝ) := by
      rw [one_mul]; exact (le_max_right 2 _).trans hs_big
    have hsr := hblow hm1 hs2 T hT_tree hT_nc G hdeg hs_exp hG_emb
    have hs_posR : (0 : ℝ) < (s : ℝ) := by positivity
    have hlogs_le : Real.log (s : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hs_posR (Nat.cast_le.mpr hs_le_ft)
    have hlogs_pos : 0 < Real.log (s : ℝ) :=
      (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hs2))
    have hrew : (s : ℝ) ^ 2 * (Real.log (s : ℝ) / (s : ℝ)) ^ (1 / (Δ : ℝ)) =
        (s : ℝ) ^ (2 - 1 / (Δ : ℝ)) * (Real.log (s : ℝ)) ^ (1 / (Δ : ℝ)) := by
      rw [Real.div_rpow hlogs_pos.le hs_posR.le, Real.rpow_sub hs_posR,
        show (s : ℝ) ^ (2 : ℝ) = (s : ℝ) ^ 2 by norm_num]
      ring
    have hs_rpow : (s : ℝ) ^ (2 - 1 / (Δ : ℝ)) ≤
        c ^ (2 - 1 / (Δ : ℝ)) * (n : ℝ) ^ (1 - 1 / (2 * (Δ : ℝ))) := by
      refine (Real.rpow_le_rpow hs_posR.le hs_ub hexp2_pos).trans_eq ?_
      rw [Real.mul_rpow hc_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn_posR.le]
      congr 2; ring
    have hm_rpow : (m : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rwa [Real.sqrt_eq_rpow] at hm_ub
    have hn_comb : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (2 * (Δ : ℝ))) =
        (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) := by
      rw [← Real.rpow_add hn_posR]; congr 1; ring
    calc (SimpleGraph.diagSizeRamseyNumber k G : ℝ)
        ≤ C_b * (m : ℝ) * ((s : ℝ) ^ (2 - 1 / (Δ : ℝ)) *
            (Real.log (s : ℝ)) ^ (1 / (Δ : ℝ))) := by
          refine hsr.trans_eq ?_; rw [mul_assoc (C_b * (m : ℝ)), hrew]
      _ ≤ C_b * (c * (n : ℝ) ^ ((1 : ℝ) / 2)) *
            ((c ^ (2 - 1 / (Δ : ℝ)) * (n : ℝ) ^ (1 - 1 / (2 * (Δ : ℝ)))) *
              (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_rpow hCb.le)
            (mul_le_mul hs_rpow (Real.rpow_le_rpow hlogs_pos.le hlogs_le (by positivity))
              (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (C_b * c * c ^ (2 - 1 / (Δ : ℝ))) *
            ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 - 1 / (2 * (Δ : ℝ)))) *
            (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by ring
      _ = (C_b * c * c ^ (2 - 1 / (Δ : ℝ))) *
            (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) := by rw [hn_comb]
      _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((by dsimp [C₃]; linarith : C_b * c * c ^ (2 - 1 / (Δ : ℝ)) ≤ C₃).trans
              ((le_max_right _ _).trans (le_max_right _ _))) (by positivity)) (by positivity)
  · have hs_lt : (s : ℝ) < max 2 (Real.exp (Real.sqrt (Real.log (n : ℝ)))) := lt_of_not_ge hs_big
    have hsr_R : (SimpleGraph.diagSizeRamseyNumber k G : ℝ) ≤ (C_e : ℝ) * ((m : ℝ) * (s : ℝ) ^ 2) :=
      (Nat.cast_le.mpr (hsmall hm1 hs1 T hT_tree hT_nc G hdeg hG_emb)).trans_eq (by push_cast; ring)
    rcases lt_or_ge n N_cut with hn_small | hn_large
    · have hn_le_N : (n : ℝ) ≤ (N_cut : ℝ) := Nat.cast_le.mpr hn_small.le
      have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hn_ge1R)
          (Real.sqrt_nonneg (n : ℝ))
        rwa [mul_one, Real.mul_self_sqrt hn_posR.le] at h1
      have hm_le_N : (m : ℝ) ≤ c * (N_cut : ℝ) :=
        hm_ub.trans (mul_le_mul_of_nonneg_left (hsqrt_le_n.trans hn_le_N) hc_pos.le)
      have hs2_le_N : (s : ℝ) ^ 2 ≤ (N_cut : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hs_le_ft).trans hn_le_N) 2
      have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) :=
        hn_ge1R.trans hn_le_rpow
      have hlog_ne : (Real.log 2) ^ (1 / (Δ : ℝ)) ≠ 0 := hlog2_rpow_pos.ne'
      calc (SimpleGraph.diagSizeRamseyNumber k G : ℝ)
          ≤ (C_e : ℝ) * ((c * (N_cut : ℝ)) * (N_cut : ℝ) ^ 2) :=
            hsr_R.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hm_le_N hs2_le_N (by positivity) (by positivity)) (by positivity))
        _ = ((C_e : ℝ) * c * (N_cut : ℝ) ^ 3 / (Real.log 2) ^ (1 / (Δ : ℝ))) *
              1 * (Real.log 2) ^ (1 / (Δ : ℝ)) := by field_simp
        _ ≤ C₁ * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
            mul_le_mul (mul_le_mul (by dsimp [C₁]; linarith) h1_le_rpow zero_le_one
              (by dsimp [C₁]; positivity)) hlogn_rpow_ge hlog2_rpow_pos.le (by positivity)
        _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (by positivity)) (by positivity)
    · have hexp16_le : Real.exp 16 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr
          ((by dsimp [N_cut]; omega : ⌈Real.exp 16⌉₊ ≤ N_cut).trans hn_large))
      have hlog16 : 16 ≤ Real.log (n : ℝ) := by
        simpa using Real.log_le_log (Real.exp_pos 16) hexp16_le
      have hsqrt4 : 4 ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have h := Real.sqrt_le_sqrt hlog16
        rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
      have hexp_ge2 : 2 ≤ Real.exp (Real.sqrt (Real.log (n : ℝ))) :=
        (by linarith : (2 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) + 1).trans (Real.add_one_le_exp _)
      have hs_le_exp : (s : ℝ) ≤ Real.exp (Real.sqrt (Real.log (n : ℝ))) :=
        (hs_lt.trans_eq (max_eq_right hexp_ge2)).le
      have hexp_sq_le_sqrt : (Real.exp (Real.sqrt (Real.log (n : ℝ)))) ^ 2 ≤ Real.sqrt (n : ℝ) := by
        have h4log : 4 * Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg (Real.log (n : ℝ)))
          rwa [Real.mul_self_sqrt (by linarith)] at hm
        have hsq_le : ((Real.exp (Real.sqrt (Real.log (n : ℝ)))) ^ 2) ^ 2 ≤
            (Real.sqrt (n : ℝ)) ^ 2 := by
          calc ((Real.exp (Real.sqrt (Real.log (n : ℝ)))) ^ 2) ^ 2
              = Real.exp (4 * Real.sqrt (Real.log (n : ℝ))) := by
                rw [← pow_mul, ← Real.exp_nat_mul]; congr 1
            _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr h4log
            _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.exp_log hn_posR, Real.sq_sqrt hn_posR.le]
        have hrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at hrt
      have hs2_le_sqrt : (s : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hs_le_exp 2).trans hexp_sq_le_sqrt
      have hms2_le : (m : ℝ) * (s : ℝ) ^ 2 ≤ c * (n : ℝ) := by
        calc (m : ℝ) * (s : ℝ) ^ 2
            ≤ (c * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
              mul_le_mul hm_ub hs2_le_sqrt (by positivity) (by positivity)
          _ = c * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
          _ = c * (n : ℝ) := by rw [Real.mul_self_sqrt hn_posR.le]
      have hlog_ne : (Real.log 2) ^ (1 / (Δ : ℝ)) ≠ 0 := hlog2_rpow_pos.ne'
      calc (SimpleGraph.diagSizeRamseyNumber k G : ℝ)
          ≤ (C_e : ℝ) * (c * (n : ℝ)) :=
            hsr_R.trans (mul_le_mul_of_nonneg_left hms2_le (by positivity))
        _ = ((C_e : ℝ) * c / (Real.log 2) ^ (1 / (Δ : ℝ))) * (n : ℝ) *
              (Real.log 2) ^ (1 / (Δ : ℝ)) := by field_simp
        _ ≤ C₂ * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
            mul_le_mul (mul_le_mul (by dsimp [C₂]; linarith) hn_le_rpow hn_posR.le
              (by dsimp [C₂]; positivity)) hlogn_rpow_ge hlog2_rpow_pos.le (by positivity)
        _ ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
              (Real.log (n : ℝ)) ^ (1 / (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) (by positivity)

/-- `\tilde{O}(n^{3 / 2 - 1 / (2 \Delta)})` existential polylog formulation of **Theorem 1.2
(`\label{thm:main}`, `main.tex:327–329`)**, matching Footnote 1 verbatim (`O(f(n)(log n)^C)` for an
absolute constant `C_log > 0`, here `C_log = 1 / Δ`). -/
theorem diagSizeRamseyNumber_tildeO_minorClosed.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : SimpleGraph.IsMinorClosedPred P)
    (hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀) :
    ∃ C C_log : ℝ, 0 < C ∧ 0 < C_log ∧
      ∀ {V_G : Type u} [Finite V_G] (G : SimpleGraph V_G),
        P G →
        (∀ v : V_G, (G.neighborSet v).ncard ≤ Δ) →
        (SimpleGraph.diagSizeRamseyNumber k G : ℝ) ≤
          C * (Nat.card V_G : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (Nat.card V_G : ℝ)) ^ C_log := by
  obtain ⟨C, hC, hmain⟩ := diagSizeRamseyNumber_le_minorClosed_sharp.{u} hk hΔ hP hproper
  exact ⟨C, 1 / (Δ : ℝ), hC, by positivity, hmain⟩

/-- **Planar Graph Size-Ramsey Bound (`main.tex:331`)** with sharp `(log n)^(1 / Δ)` factor: every
bounded-degree Wagner-planar graph `G` on `n = Nat.card V_G` vertices satisfies
`(diagSizeRamseyNumber k G : ℝ) ≤ C * n ^ (3 / 2 - 1 / (2 * Δ)) * (log n) ^ (1 / Δ)`. -/
theorem diagSizeRamseyNumber_le_planar_sharp.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V_G : Type u} [Finite V_G] (G : SimpleGraph V_G),
        G.IsWagnerPlanar →
        (∀ v : V_G, (G.neighborSet v).ncard ≤ Δ) →
        (SimpleGraph.diagSizeRamseyNumber k G : ℝ) ≤
          C * (Nat.card V_G : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (Nat.card V_G : ℝ)) ^ (1 / (Δ : ℝ)) := by
  let P : ∀ {X : Type u}, SimpleGraph X → Prop :=
    fun G ↦ ¬ (SimpleGraph.completeGraph (Fin 5)).IsMinor G
  have hP : SimpleGraph.IsMinorClosedPred P :=
    SimpleGraph.isMinorClosedPred_not_isMinor (SimpleGraph.completeGraph (Fin 5))
  have hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀ := by
    refine ⟨ULift.{u} (Fin 5), inferInstance, SimpleGraph.completeGraph (ULift.{u} (Fin 5)), ?_⟩
    dsimp [P]; push Not
    exact SimpleGraph.IsMinor.of_injective_of_adj ULift.up_injective fun _ _ h ↦
      ULift.up_injective.ne h
  obtain ⟨C, hC, hmain⟩ := diagSizeRamseyNumber_le_minorClosed_sharp.{u} hk hΔ hP hproper
  exact ⟨C, hC, fun G hW hdeg ↦ hmain G hW.not_isMinor_completeGraph_fin5 hdeg⟩

/-- `\tilde{O}(n^{3 / 2 - 1 / (2 \Delta)})` existential polylog formulation of the **Planar Graph
Size-Ramsey Bound (`main.tex:331`)**. -/
theorem diagSizeRamseyNumber_tildeO_planar.{u}
    {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) :
    ∃ C C_log : ℝ, 0 < C ∧ 0 < C_log ∧
      ∀ {V_G : Type u} [Finite V_G] (G : SimpleGraph V_G),
        G.IsWagnerPlanar →
        (∀ v : V_G, (G.neighborSet v).ncard ≤ Δ) →
        (SimpleGraph.diagSizeRamseyNumber k G : ℝ) ≤
          C * (Nat.card V_G : ℝ) ^ ((3 : ℝ) / 2 - 1 / (2 * (Δ : ℝ))) *
            (Real.log (Nat.card V_G : ℝ)) ^ C_log := by
  obtain ⟨C, hC, hmain⟩ := diagSizeRamseyNumber_le_planar_sharp.{u} hk hΔ
  exact ⟨C, 1 / (Δ : ℝ), hC, by positivity, hmain⟩

/-- Concrete non-vacuity witness for `diagSizeRamseyNumber_le_planar_sharp` on `cycleGraph 4`
(`k = 2`, `Δ = 2`, `n = 4`). -/
theorem exists_main_planar_bound_cycleGraph_four :
    ∃ C : ℝ, 0 < C ∧
      (SimpleGraph.diagSizeRamseyNumber 2 (SimpleGraph.cycleGraph 4) : ℝ) ≤
        C * (4 : ℝ) ^ ((5 : ℝ) / 4) * (Real.log 4) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, hmain⟩ := diagSizeRamseyNumber_le_planar_sharp.{0} (k := 2) (Δ := 2)
    (by omega) (by omega)
  refine ⟨C, hC, ?_⟩
  have h := hmain (SimpleGraph.cycleGraph 4)
    (SimpleGraph.isWagnerPlanar_of_card_le_four _ (by simp))
    (fun v ↦ by
      rw [← (SimpleGraph.cycleGraph 4).coe_neighborFinset v, Set.ncard_coe_finset,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact (SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := v)).le)
  have hc4 : (Nat.card (Fin 4) : ℝ) = 4 := by simp
  rw [hc4] at h
  exact h.trans_eq (by norm_num)

end Papers.arxiv_2307_12028

