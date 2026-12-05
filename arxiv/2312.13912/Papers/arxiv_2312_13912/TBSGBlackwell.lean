module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13912.TBSGDiscounted
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-!
# Blackwell Discount Threshold, Simple-Pole Laurent Expansion, and Multichain Bellman System

This module proves:
* Polynomial sign stability near `γ = 1` yielding simultaneous Blackwell-optimal pure positional
  policies (`exists_blackwell_gamma_tbsg`),
* Elementary simple-pole Laurent expansion `(1 - γ) * v_γ(σ, π)(s) = g(s) + (1 - γ) * h(s) +
  O((1 - γ)^2)` as `γ ↗ 1` (`rational_simple_pole_laurent`),
* Existence of multichain gain/bias vectors `(g, h)` satisfying the full two-player Bellman
  inequalities and equalities (`exists_multichain_bellman_tbsg`).
-/

public section

open Filter Polynomial Matrix
open scoped Topology

namespace Papers.arxiv_2312_13912

section BlackwellLaurent

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma eventually_Ioo_nhdsLT {γ₀ : ℝ} (hγ₀1 : γ₀ < 1) :
    ∀ᶠ γ : ℝ in 𝓝[<] 1, γ₀ < γ ∧ γ < 1 :=
  Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hγ₀1)) self_mem_nhdsWithin

private lemma tendsto_finset_sum_real {ι : Type*} {l : Filter ℝ} (t : Finset ι)
    (f : ι → ℝ → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Any finite set of real polynomials has no roots in `(γ₀, 1)` for some `γ₀ ∈ [0, 1)`. -/
theorem exists_gamma_no_roots (F : Finset ℝ[X]) :
    ∃ γ₀ : ℝ, 0 ≤ γ₀ ∧ γ₀ < 1 ∧
      ∀ p ∈ F, p ≠ 0 → ∀ γ : ℝ, γ₀ < γ → γ < 1 → p.eval γ ≠ 0 := by
  classical
  let R : Finset ℝ :=
    (F.biUnion fun p ↦ p.roots.toFinset).filter (fun r : ℝ ↦ r < 1)
  let γ₀ : ℝ := max 0 (if h : R.Nonempty then R.max' h else 0)
  have hγ₀0 : 0 ≤ γ₀ := le_max_left _ _
  have hγ₀1 : γ₀ < 1 := by
    apply max_lt zero_lt_one
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.max'_mem R h)).2
    · exact zero_lt_one
  refine ⟨γ₀, hγ₀0, hγ₀1, fun p hp hp0 γ hγlo hγhi hroot ↦ ?_⟩
  have hmemR : γ ∈ R := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩, hγhi⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hroot
  have hle : γ ≤ γ₀ := by
    have hne : R.Nonempty := ⟨γ, hmemR⟩
    exact (Finset.le_max' R γ hmemR).trans (by simp [γ₀, hne])
  linarith

/-- Sign stability: if a polynomial has no roots in `(γ₀, 1)` and is `≥ 0` at one point
`γ₁ ∈ (γ₀, 1)`, then it is `≥ 0` everywhere on `(γ₀, 1)`. -/
theorem poly_nonneg_of_no_roots {p : ℝ[X]} {γ₀ γ₁ : ℝ}
    (hno : p ≠ 0 → ∀ γ, γ₀ < γ → γ < 1 → p.eval γ ≠ 0)
    (hγ₁lo : γ₀ < γ₁) (hγ₁hi : γ₁ < 1) (hge : 0 ≤ p.eval γ₁) :
    ∀ γ, γ₀ < γ → γ < 1 → 0 ≤ p.eval γ := by
  by_cases hp0 : p = 0
  · intro γ _ _; simp [hp0]
  · intro γ hγlo hγhi
    by_contra hlt
    push Not at hlt
    have hpos : 0 < p.eval γ₁ := lt_of_le_of_ne hge (Ne.symm (hno hp0 γ₁ hγ₁lo hγ₁hi))
    rcases le_total γ γ₁ with hle | hle
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle p.continuous.continuousOn ⟨hlt.le, hpos.le⟩
      exact hno hp0 c (lt_of_lt_of_le hγlo hc.1) (lt_of_le_of_lt hc.2 hγ₁hi) hce
    · obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle p.continuous.continuousOn ⟨hlt.le, hpos.le⟩
      exact hno hp0 c (lt_of_lt_of_le hγ₁lo hc.1) (lt_of_le_of_lt hc.2 hγhi) hce

/-- **Strong discounted Blackwell threshold for finite TBSGs**: there exists `γ₀ ∈ [0, 1)` and
pure positional policies `(σ*, π*)` such that for EVERY `γ ∈ (γ₀, 1)`:
1. `(σ*, π*)` is `γ`-optimal (`v_γ(σ*, π*) = tbsgDiscValue G γ`), AND
2. any pure positional pair `(σ, π)` that is `γ`-optimal at SOME `γ₁ ∈ (γ₀, 1)` has
   `v_γ(σ, π) = tbsgDiscValue G γ` for ALL `γ ∈ (γ₀, 1)`. -/
theorem exists_blackwell_gamma_tbsg (G : TBSG S A) :
    ∃ (γ₀ : ℝ) (_ : 0 ≤ γ₀) (_ : γ₀ < 1)
      (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G),
      (∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
        (∀ s, tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy =
          tbsgDiscValue G hγ0 hγ1 s) ∧
        (∀ s a, G.isMax s = true → a ∈ G.avail s →
          bellmanStep G γ (tbsgDiscValue G hγ0 hγ1) s a ≤ tbsgDiscValue G hγ0 hγ1 s) ∧
        (∀ s b, G.isMax s = false → b ∈ G.avail s →
          tbsgDiscValue G hγ0 hγ1 s ≤ bellmanStep G γ (tbsgDiscValue G hγ0 hγ1) s b)) ∧
      (∀ (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G)
        (γ₁ : ℝ) (hγ₁0 : 0 ≤ γ₁) (hγ₁1 : γ₁ < 1),
        γ₀ < γ₁ →
        (∀ s, tbsgValDiscFrom G γ₁ s σ.toMaxPolicy π.toMinPolicy =
          tbsgDiscValue G hγ₁0 hγ₁1 s) →
        ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
          ∀ s, tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy =
            tbsgDiscValue G hγ0 hγ1 s) := by
  classical
  let bellPoly (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) (a : A) : ℝ[X] :=
    purePosNumPoly G σ π s -
      (Polynomial.C (G.reward s a) * purePosDenomPoly G σ π +
        Polynomial.X * ∑ s' : S, Polynomial.C (pmfToReal (G.trans s a) s') *
          purePosNumPoly G σ π s')
  let diffPoly (σ₁ σ₂ : PurePosMaxPolicy G) (π₁ π₂ : PurePosMinPolicy G) (s : S) : ℝ[X] :=
    purePosNumPoly G σ₁ π₁ s * purePosDenomPoly G σ₂ π₂ -
      purePosNumPoly G σ₂ π₂ s * purePosDenomPoly G σ₁ π₁
  let F1 : Finset ℝ[X] :=
    Finset.univ.biUnion fun p : PurePosMaxPolicy G × PurePosMinPolicy G × S × A ↦
      {bellPoly p.1 p.2.1 p.2.2.1 p.2.2.2}
  let F2 : Finset ℝ[X] :=
    Finset.univ.biUnion fun p :
        PurePosMaxPolicy G × PurePosMinPolicy G × PurePosMaxPolicy G × PurePosMinPolicy G × S ↦
      {diffPoly p.1 p.2.2.1 p.2.1 p.2.2.2.1 p.2.2.2.2}
  obtain ⟨γ₀, hγ₀0, hγ₀1, hno⟩ := exists_gamma_no_roots (F1 ∪ F2)
  set γ₁ : ℝ := (γ₀ + 1) / 2 with hγ₁_def
  have hγ₁lo : γ₀ < γ₁ := by linarith
  have hγ₁hi : γ₁ < 1 := by linarith
  have hγ₁0 : 0 ≤ γ₁ := by linarith
  obtain ⟨σs, πs, hσs, hπs, _⟩ := tbsg_disc_pure_positional_determinacy G hγ₁0 hγ₁hi
  have hv₁ : ∀ s, tbsgValDiscFrom G γ₁ s σs.toMaxPolicy πs.toMinPolicy =
      tbsgDiscValue G hγ₁0 hγ₁hi s :=
    fun s ↦ le_antisymm (hπs s σs.toMaxPolicy) (hσs s πs.toMinPolicy)
  have hbell_eval : ∀ (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G)
      (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) (a : A),
      (bellPoly σ π s a).eval γ =
        (purePosDenomPoly G σ π).eval γ *
          (tbsgValDiscFrom G γ s σ.toMaxPolicy π.toMinPolicy -
            bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σ.toMaxPolicy π.toMinPolicy) s a) := by
    intro σ π γ hγ0 hγ1 s a
    have hden_ne : (purePosDenomPoly G σ π).eval γ ≠ 0 :=
      purePosDenomPoly_eval_ne_zero G σ π hγ0 hγ1
    have hsum_eval :
        (∑ s' : S, Polynomial.C (pmfToReal (G.trans s a) s') * purePosNumPoly G σ π s').eval γ =
          ∑ s' : S, pmfToReal (G.trans s a) s' * (purePosNumPoly G σ π s').eval γ := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp
    simp only [bellPoly, bellmanStep_eq, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hsum_eval]
    simp_rw [tbsgValDiscFrom_eq_poly_div G σ π hγ0 hγ1, ← mul_div_assoc, ← Finset.sum_div]
    field_simp [hden_ne]
  have hopt_all : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
      ∀ s, tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy =
        tbsgDiscValue G hγ0 hγ1 s := by
    intro γ hγ0 hγ1 hγlo
    let vγ := fun s ↦ tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy
    have hfp : shapleyOp G γ vγ = vγ := by
      ext s
      have heq_own : bellmanStep G γ vγ s (tbsgPureAction G σs πs s) = vγ s := by
        have hlin := purePos_discValue_linear_eq G hγ0 hγ1 σs πs
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
        have hlin_s := congrFun hlin s
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          purePosTransMatrix_apply, purePosRewardVec_apply] at hlin_s
        rw [bellmanStep_eq]; linarith
      cases hs : G.isMax s with
      | true =>
        rw [shapleyOp_of_isMax G γ vγ s hs]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun a ha ↦ ?_
          have hmem : bellPoly σs πs s a ∈ F1 ∪ F2 :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨(σs, πs, s, a), Finset.mem_univ _, Finset.mem_singleton_self _⟩)
          have hge1 : 0 ≤ (bellPoly σs πs s a).eval γ₁ := by
            rw [hbell_eval σs πs γ₁ hγ₁0 hγ₁hi s a]
            have hden := purePosDenomPoly_eval_pos G σs πs hγ₁0 hγ₁hi
            have hstep : bellmanStep G γ₁ (tbsgDiscValue G hγ₁0 hγ₁hi) s a ≤
                tbsgDiscValue G hγ₁0 hγ₁hi s := by
              have hfp1 := congrFun (shapleyOp_tbsgDiscValue G hγ₁0 hγ₁hi) s
              rw [← hfp1, shapleyOp_of_isMax G γ₁ _ s hs]
              exact Finset.le_sup' _ ha
            have hfun : (fun s' ↦ tbsgValDiscFrom G γ₁ s' σs.toMaxPolicy πs.toMinPolicy) =
                tbsgDiscValue G hγ₁0 hγ₁hi := funext hv₁
            rw [hfun, hv₁ s]
            exact mul_nonneg hden.le (sub_nonneg.mpr hstep)
          have hge :=
            poly_nonneg_of_no_roots (fun h0 ↦ hno _ hmem h0) hγ₁lo hγ₁hi hge1 γ hγlo hγ1
          rw [hbell_eval σs πs γ hγ0 hγ1 s a] at hge
          have hden := purePosDenomPoly_eval_pos G σs πs hγ0 hγ1
          have hsub : 0 ≤ vγ s - bellmanStep G γ vγ s a :=
            nonneg_of_mul_nonneg_right hge hden
          linarith
        · have hact : tbsgPureAction G σs πs s ∈ G.avail s :=
            tbsgPureAction_mem_avail G σs πs s
          exact heq_own ▸ Finset.le_sup' (bellmanStep G γ vγ s) hact
      | false =>
        rw [shapleyOp_of_isMin G γ vγ s hs]
        apply le_antisymm
        · have hact : tbsgPureAction G σs πs s ∈ G.avail s :=
            tbsgPureAction_mem_avail G σs πs s
          exact (Finset.inf'_le (bellmanStep G γ vγ s) hact).trans_eq heq_own
        · refine Finset.le_inf' _ _ fun b hb ↦ ?_
          have hmem : bellPoly σs πs s b ∈ F1 ∪ F2 :=
            Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨(σs, πs, s, b), Finset.mem_univ _, Finset.mem_singleton_self _⟩)
          have hle1 : 0 ≤ (-bellPoly σs πs s b).eval γ₁ := by
            rw [Polynomial.eval_neg, hbell_eval σs πs γ₁ hγ₁0 hγ₁hi s b]
            have hden := purePosDenomPoly_eval_pos G σs πs hγ₁0 hγ₁hi
            have hstep : tbsgDiscValue G hγ₁0 hγ₁hi s ≤
                bellmanStep G γ₁ (tbsgDiscValue G hγ₁0 hγ₁hi) s b := by
              have hfp1 := congrFun (shapleyOp_tbsgDiscValue G hγ₁0 hγ₁hi) s
              rw [← hfp1, shapleyOp_of_isMin G γ₁ _ s hs]
              exact Finset.inf'_le _ hb
            have hfun : (fun s' ↦ tbsgValDiscFrom G γ₁ s' σs.toMaxPolicy πs.toMinPolicy) =
                tbsgDiscValue G hγ₁0 hγ₁hi := funext hv₁
            rw [hfun, hv₁ s]
            nlinarith
          have hneg : ∀ (h0 : -bellPoly σs πs s b ≠ 0) (x : ℝ), γ₀ < x → x < 1 →
              (-bellPoly σs πs s b).eval x ≠ 0 := by
            intro h0 x hx1 hx2 hx
            have h0' : bellPoly σs πs s b ≠ 0 := fun heq ↦ h0 (by simp [heq])
            exact hno _ hmem h0' x hx1 hx2 (by simpa using hx)
          have hle := poly_nonneg_of_no_roots hneg hγ₁lo hγ₁hi hle1 γ hγlo hγ1
          rw [Polynomial.eval_neg, hbell_eval σs πs γ hγ0 hγ1 s b] at hle
          have hden := purePosDenomPoly_eval_pos G σs πs hγ0 hγ1
          nlinarith
    exact congrFun (tbsgDiscValue_unique G hγ0 hγ1 hfp)
  refine ⟨γ₀, hγ₀0, hγ₀1, σs, πs, ?_, ?_⟩
  · intro γ hγ0 hγ1 hγlo
    refine ⟨hopt_all γ hγ0 hγ1 hγlo, ?_, ?_⟩
    · intro s a hs ha
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hγ1) s
      rw [← hfp, shapleyOp_of_isMax G γ _ s hs]
      exact Finset.le_sup' _ ha
    · intro s b hs hb
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hγ1) s
      rw [← hfp, shapleyOp_of_isMin G γ _ s hs]
      exact Finset.inf'_le _ hb
  · intro σ π γ₂ hγ₂0 hγ₂1 hγ₂lo hval₂ γ hγ0 hγ1 hγlo s
    have hmem : diffPoly σ σs π πs s ∈ F1 ∪ F2 :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(σ, π, σs, πs, s), Finset.mem_univ _, Finset.mem_singleton_self _⟩)
    have hzero₂ : (diffPoly σ σs π πs s).eval γ₂ = 0 := by
      have heq : tbsgValDiscFrom G γ₂ s σ.toMaxPolicy π.toMinPolicy =
          tbsgValDiscFrom G γ₂ s σs.toMaxPolicy πs.toMinPolicy :=
        (hval₂ s).trans (hopt_all γ₂ hγ₂0 hγ₂1 hγ₂lo s).symm
      rw [tbsgValDiscFrom_eq_poly_div G σ π hγ₂0 hγ₂1 s,
        tbsgValDiscFrom_eq_poly_div G σs πs hγ₂0 hγ₂1 s] at heq
      have hd1 := purePosDenomPoly_eval_ne_zero G σ π hγ₂0 hγ₂1
      have hd2 := purePosDenomPoly_eval_ne_zero G σs πs hγ₂0 hγ₂1
      simp only [diffPoly, Polynomial.eval_sub, Polynomial.eval_mul]
      have hcross := (div_eq_div_iff hd1 hd2).mp heq
      linarith
    have hpoly0 : diffPoly σ σs π πs s = 0 := by
      by_contra hne
      exact hno _ hmem hne γ₂ hγ₂lo hγ₂1 hzero₂
    have hzeroγ : (diffPoly σ σs π πs s).eval γ = 0 := by simp [hpoly0]
    simp only [diffPoly, Polynomial.eval_sub, Polynomial.eval_mul] at hzeroγ
    rw [← hopt_all γ hγ0 hγ1 hγlo s,
      tbsgValDiscFrom_eq_poly_div G σ π hγ0 hγ1 s,
      tbsgValDiscFrom_eq_poly_div G σs πs hγ0 hγ1 s]
    have hd1 := purePosDenomPoly_eval_ne_zero G σ π hγ0 hγ1
    have hd2 := purePosDenomPoly_eval_ne_zero G σs πs hγ0 hγ1
    exact (div_eq_div_iff hd1 hd2).mpr (by linarith)

/-! ### Simple-Pole Laurent Expansion of Rational Functions Bounded by `C / (1 - γ)` -/

/-- Any rational function `p(γ) / q(γ)` satisfying `q(γ) ≠ 0` and `|(1 - γ) * (p(γ) / q(γ))| ≤ C`
on `(γ₀, 1)` admits a first-order Laurent expansion at `γ = 1`:
`(1 - γ) * (p(γ) / q(γ)) = g + (1 - γ) * h + O((1 - γ)²)` as `γ ↗ 1`. -/
theorem rational_simple_pole_laurent (p q : ℝ[X]) {γ₀ C : ℝ} (hγ₀1 : γ₀ < 1)
    (hq : ∀ γ, γ₀ < γ → γ < 1 → q.eval γ ≠ 0)
    (hbdd : ∀ γ, γ₀ < γ → γ < 1 → |(1 - γ) * (p.eval γ / q.eval γ)| ≤ C) :
    ∃ (g h : ℝ),
      Tendsto (fun γ : ℝ ↦ (1 - γ) * (p.eval γ / q.eval γ)) (𝓝[<] 1) (𝓝 g) ∧
      Tendsto (fun γ : ℝ ↦ p.eval γ / q.eval γ - g / (1 - γ)) (𝓝[<] 1) (𝓝 h) := by
  by_cases hp0 : p = 0
  · refine ⟨0, 0, ?_, ?_⟩ <;> simp [hp0]
  have hq0 : q ≠ 0 := by
    intro h0
    exact hq ((γ₀ + 1) / 2) (by linarith) (by linarith) (by simp [h0])
  obtain ⟨p₁, hp_eq, hp_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 1
  obtain ⟨q₁, hq_eq, hq_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq0 1
  set a := p.rootMultiplicity 1
  set b := q.rootMultiplicity 1
  have hp1_ne : p₁.eval 1 ≠ 0 := fun h ↦ hp_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hq1_ne : q₁.eval 1 ≠ 0 := fun h ↦ hq_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hba : b ≤ a + 1 := by
    by_contra hlt
    push Not at hlt
    set k := b - (a + 1)
    have hk : 1 ≤ k := by omega
    have hq_cont : Tendsto (fun γ : ℝ ↦ |p₁.eval γ / q₁.eval γ|) (𝓝[<] 1)
        (𝓝 |p₁.eval 1 / q₁.eval 1|) :=
      (p₁.continuous.continuousWithinAt.div q₁.continuous.continuousWithinAt hq1_ne).abs
    have hpos : 0 < |p₁.eval 1 / q₁.eval 1| := abs_pos.mpr (div_ne_zero hp1_ne hq1_ne)
    have hev_val : ∀ᶠ γ : ℝ in 𝓝[<] 1, |p₁.eval 1 / q₁.eval 1| / 2 ≤ |p₁.eval γ / q₁.eval γ| :=
      hq_cont.eventually (Ici_mem_nhds (by linarith))
    have hev_dom : ∀ᶠ γ : ℝ in 𝓝[<] 1, γ₀ < γ ∧ γ < 1 := eventually_Ioo_nhdsLT hγ₀1
    have hpow_lim : Tendsto (fun γ : ℝ ↦ (1 - γ) ^ k) (𝓝[<] 1) (𝓝 0) := by
      have hsub : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] 1) (𝓝 0) := by
        have hc : ContinuousWithinAt (fun γ : ℝ ↦ 1 - γ) (Set.Iio 1) 1 :=
          (continuous_const.sub continuous_id).continuousWithinAt
        simpa using hc.tendsto
      simpa [zero_pow (by omega : k ≠ 0)] using hsub.pow k
    let δ := |p₁.eval 1 / q₁.eval 1| / (2 * (max C 0 + 1))
    have hδ : 0 < δ := by positivity
    have hev_small : ∀ᶠ γ : ℝ in 𝓝[<] 1, (1 - γ) ^ k < δ :=
      hpow_lim.eventually (Iio_mem_nhds hδ)
    obtain ⟨γ, ⟨hγlo, hγhi⟩, hval, hsm⟩ := (hev_dom.and (hev_val.and hev_small)).exists
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγhi
    have hγm1 : γ - 1 ≠ 0 := by linarith
    have hq1γ : q₁.eval γ ≠ 0 := by
      intro h0
      apply hq γ hγlo hγhi
      rw [hq_eq, Polynomial.eval_mul, h0, mul_zero]
    have hratio :
        |(1 - γ) * (p.eval γ / q.eval γ)| =
          |p₁.eval γ / q₁.eval γ| / (1 - γ) ^ k := by
      rw [hp_eq, hq_eq, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hb_eq : b = (a + 1) + k := by omega
      rw [hb_eq, pow_add, pow_succ]
      have hneg : |γ - 1| = 1 - γ := by rw [abs_of_neg (by linarith)]; ring
      have h1 : (1 - γ) * (((γ - 1) ^ a * p₁.eval γ) /
          (((γ - 1) ^ a * (γ - 1)) * (γ - 1) ^ k * q₁.eval γ)) =
          -(p₁.eval γ / q₁.eval γ) / (γ - 1) ^ k := by
        have hpa : (γ - 1) ^ a ≠ 0 := pow_ne_zero a hγm1
        have hpk : (γ - 1) ^ k ≠ 0 := pow_ne_zero k hγm1
        field_simp [hpa, hγm1, hpk, hq1γ]
        ring
      rw [h1, abs_div, abs_neg, abs_pow, hneg]
    have hbound := hbdd γ hγlo hγhi
    rw [hratio, div_le_iff₀ (pow_pos h1γ k)] at hbound
    have hC : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    have hstep1 : |p₁.eval 1 / q₁.eval 1| / 2 ≤ (max C 0 + 1) * (1 - γ) ^ k := by
      calc
        |p₁.eval 1 / q₁.eval 1| / 2 ≤ |p₁.eval γ / q₁.eval γ| := hval
        _ ≤ C * (1 - γ) ^ k := hbound
        _ ≤ (max C 0 + 1) * (1 - γ) ^ k := by gcongr
    have hstep2 : (max C 0 + 1) * (1 - γ) ^ k < (max C 0 + 1) * δ :=
      mul_lt_mul_of_pos_left hsm (by positivity)
    have hstep3 : (max C 0 + 1) * δ = |p₁.eval 1 / q₁.eval 1| / 2 := by
      dsimp [δ]; field_simp [show (max C 0 + 1 : ℝ) ≠ 0 by positivity]
    linarith
  set d := a + 1 - b
  let rPoly : ℝ[X] := -(Polynomial.X - Polynomial.C 1) ^ d * p₁
  have hR_eq : ∀ γ, γ₀ < γ → γ < 1 →
      (1 - γ) * (p.eval γ / q.eval γ) = rPoly.eval γ / q₁.eval γ := by
    intro γ hγlo hγhi
    have hγm1 : γ - 1 ≠ 0 := by linarith
    have hq1γ : q₁.eval γ ≠ 0 := by
      intro h0; exact hq γ hγlo hγhi (by rw [hq_eq, Polynomial.eval_mul, h0, mul_zero])
    rw [hp_eq, hq_eq]
    simp only [rPoly, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have ha1 : a + 1 = b + d := by omega
    have hpow : (γ - 1) ^ a * (γ - 1) = (γ - 1) ^ b * (γ - 1) ^ d := by
      rw [← pow_succ, ha1, pow_add]
    have hpb : (γ - 1) ^ b ≠ 0 := pow_ne_zero b hγm1
    field_simp [hpb, hq1γ]
    linear_combination -p₁.eval γ * hpow
  let g : ℝ := rPoly.eval 1 / q₁.eval 1
  have hg_lim : Tendsto (fun γ : ℝ ↦ (1 - γ) * (p.eval γ / q.eval γ)) (𝓝[<] 1) (𝓝 g) := by
    have hcont : Tendsto (fun γ : ℝ ↦ rPoly.eval γ / q₁.eval γ) (𝓝[<] 1) (𝓝 g) :=
      rPoly.continuous.continuousWithinAt.div q₁.continuous.continuousWithinAt hq1_ne
    refine hcont.congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hγlo, hγhi⟩
    exact (hR_eq γ hγlo hγhi).symm
  have hdvd : (Polynomial.X - Polynomial.C 1) ∣ (rPoly - Polynomial.C g * q₁) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, g,
      div_mul_cancel₀ _ hq1_ne, sub_self]
  obtain ⟨uPoly, hu_eq⟩ := hdvd
  let h : ℝ := -uPoly.eval 1 / q₁.eval 1
  have hh_lim : Tendsto (fun γ : ℝ ↦ p.eval γ / q.eval γ - g / (1 - γ)) (𝓝[<] 1) (𝓝 h) := by
    have hcont : Tendsto (fun γ : ℝ ↦ -uPoly.eval γ / q₁.eval γ) (𝓝[<] 1) (𝓝 h) :=
      (uPoly.continuous.neg.continuousWithinAt).div q₁.continuous.continuousWithinAt hq1_ne
    refine hcont.congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hγlo, hγhi⟩
    have h1γ : 1 - γ ≠ 0 := by linarith
    have hq1γ : q₁.eval γ ≠ 0 := by
      intro h0; exact hq γ hγlo hγhi (by rw [hq_eq, Polynomial.eval_mul, h0, mul_zero])
    have huγ : rPoly.eval γ - g * q₁.eval γ = (γ - 1) * uPoly.eval γ := by
      have := congrArg (Polynomial.eval γ) hu_eq
      simpa using this
    have hR := hR_eq γ hγlo hγhi
    have hpq : p.eval γ / q.eval γ = rPoly.eval γ / (q₁.eval γ * (1 - γ)) := by
      rw [← div_div, ← hR, mul_div_cancel_left₀ _ h1γ]
    rw [hpq]
    field_simp [h1γ, hq1γ]
    linarith
  exact ⟨g, h, hg_lim, hh_lim⟩

/-- **Multichain Bellman inequalities from the Blackwell Laurent expansion**: for any finite TBSG
`G`, any Blackwell-optimal pure positional pair `(σ*, π*)` admits gain and bias vectors
`g, h : S → ℝ` satisfying:
* `g` is exact along `(σ*, π*)`, superharmonic for Max, and subharmonic for Min;
* `h` satisfies the exact Bellman equations along `(σ*, π*)`, `≤` for all Max actions, and `≥`
  for all Min actions! -/
theorem exists_multichain_bellman_tbsg (G : TBSG S A)
    {γ₀ : ℝ} (hγ₀0 : 0 ≤ γ₀) (hγ₀1 : γ₀ < 1)
    (σs : PurePosMaxPolicy G) (πs : PurePosMinPolicy G)
    (hopt : ∀ (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1), γ₀ < γ →
      ∀ s, tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy =
        tbsgDiscValue G hγ0 hγ1 s) :
    ∃ g h : S → ℝ,
      (∀ s, Tendsto (fun γ : ℝ ↦ (1 - γ) * tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy)
        (𝓝[<] 1) (𝓝 (g s))) ∧
      (∀ s a, G.isMax s = true → a ∈ G.avail s →
        (∑ s' : S, pmfToReal (G.trans s a) s' * g s') ≤ g s ∧
        G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h s' ≤ g s + h s) ∧
      (∀ s (hs : G.isMax s = true),
        (∑ s' : S, pmfToReal (G.trans s (σs.act s hs)) s' * g s') = g s ∧
        G.reward s (σs.act s hs) +
          ∑ s' : S, pmfToReal (G.trans s (σs.act s hs)) s' * h s' = g s + h s) ∧
      (∀ s b, G.isMax s = false → b ∈ G.avail s →
        g s ≤ (∑ s' : S, pmfToReal (G.trans s b) s' * g s') ∧
        g s + h s ≤ G.reward s b + ∑ s' : S, pmfToReal (G.trans s b) s' * h s') ∧
      (∀ s (hs : G.isMax s = false),
        (∑ s' : S, pmfToReal (G.trans s (πs.act s hs)) s' * g s') = g s ∧
        G.reward s (πs.act s hs) +
          ∑ s' : S, pmfToReal (G.trans s (πs.act s hs)) s' * h s' = g s + h s) := by
  classical
  have _ : Nonempty A := ⟨(G.avail_nonempty G.init).choose⟩
  have _ : Nonempty (S × A) := ⟨(G.init, (G.avail_nonempty G.init).choose)⟩
  let R := rewardBound (Function.uncurry G.reward)
  have hL : ∀ s : S, ∃ g h : ℝ,
      Tendsto (fun γ : ℝ ↦ (1 - γ) * ((purePosNumPoly G σs πs s).eval γ /
        (purePosDenomPoly G σs πs).eval γ)) (𝓝[<] 1) (𝓝 g) ∧
      Tendsto (fun γ : ℝ ↦ (purePosNumPoly G σs πs s).eval γ /
        (purePosDenomPoly G σs πs).eval γ - g / (1 - γ)) (𝓝[<] 1) (𝓝 h) := by
    intro s
    refine rational_simple_pole_laurent (C := R) (purePosNumPoly G σs πs s)
      (purePosDenomPoly G σs πs) hγ₀1
      (fun γ hlo hhi ↦ purePosDenomPoly_eval_ne_zero G σs πs (le_trans hγ₀0 hlo.le) hhi)
      (fun γ hlo hhi ↦ ?_)
    have hγ0 : 0 ≤ γ := le_trans hγ₀0 hlo.le
    rw [← tbsgValDiscFrom_eq_poly_div G σs πs hγ0 hhi s, abs_mul, abs_of_pos (sub_pos.mpr hhi)]
    have hbd := abs_tbsgValDiscFrom_le G hγ0 hhi s σs.toMaxPolicy πs.toMinPolicy
    have h1γ : 0 < 1 - γ := sub_pos.mpr hhi
    calc
      (1 - γ) * |tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy|
        ≤ (1 - γ) * (R / (1 - γ)) := mul_le_mul_of_nonneg_left hbd h1γ.le
      _ = R := mul_div_cancel₀ R h1γ.ne'
  choose g h₀ hg_lim hh_lim using hL
  have hg_val : ∀ s, Tendsto
      (fun γ : ℝ ↦ (1 - γ) * tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy)
      (𝓝[<] 1) (𝓝 (g s)) := by
    intro s
    refine (hg_lim s).congr' ?_
    filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
    rw [tbsgValDiscFrom_eq_poly_div G σs πs (le_trans hγ₀0 hlo.le) hhi s]
  have hid : Tendsto (fun γ : ℝ ↦ γ) (𝓝[<] 1) (𝓝 1) := continuous_id.continuousWithinAt
  have hlim_gain : ∀ s a,
      Tendsto (fun γ : ℝ ↦
        (1 - γ) * (bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy)
          s a - tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy))
        (𝓝[<] 1) (𝓝 ((∑ s' : S, pmfToReal (G.trans s a) s' * g s') - g s)) := by
    intro s a
    have h1 : Tendsto (fun γ : ℝ ↦ (1 - γ) * G.reward s a) (𝓝[<] 1) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).mul_const (G.reward s a)
    have h2 : Tendsto (fun γ : ℝ ↦
        γ * ∑ s' : S, pmfToReal (G.trans s a) s' *
          ((1 - γ) * tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy))
        (𝓝[<] 1) (𝓝 (1 * ∑ s' : S, pmfToReal (G.trans s a) s' * g s')) :=
      hid.mul (tendsto_finset_sum_real Finset.univ _ _ fun s' _ ↦ (hg_val s').const_mul _)
    have h3 := (h1.add h2).sub (hg_val s)
    simp only [zero_add, one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ _
    rw [bellmanStep_eq]
    have hsum_eq :
        γ * ∑ s' : S, pmfToReal (G.trans s a) s' *
            ((1 - γ) * tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) =
          (1 - γ) * (γ * ∑ s' : S, pmfToReal (G.trans s a) s' *
            tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsum_eq]
    ring
  have hlim_bias : ∀ s a, (∑ s' : S, pmfToReal (G.trans s a) s' * g s') = g s →
      Tendsto (fun γ : ℝ ↦
        bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy)
          s a - tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy)
        (𝓝[<] 1)
        (𝓝 (G.reward s a + (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - g s - h₀ s)) := by
    intro s a hPg
    have hh_val : ∀ s', Tendsto
        (fun γ : ℝ ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy - g s' / (1 - γ))
        (𝓝[<] 1) (𝓝 (h₀ s')) := by
      intro s'
      refine (hh_lim s').congr' ?_
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      rw [tbsgValDiscFrom_eq_poly_div G σs πs (le_trans hγ₀0 hlo.le) hhi s']
    have hsum : Tendsto (fun γ : ℝ ↦
        G.reward s a - g s +
          γ * ∑ s' : S, pmfToReal (G.trans s a) s' *
            (tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy - g s' / (1 - γ)) -
          (tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy - g s / (1 - γ)))
        (𝓝[<] 1)
        (𝓝 (G.reward s a - g s + 1 * (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - h₀ s)) :=
      (tendsto_const_nhds.add (hid.mul
        (tendsto_finset_sum_real Finset.univ _ _ fun s' _ ↦ (hh_val s').const_mul _))).sub
        (hh_val s)
    have hlim_eq :
        G.reward s a - g s + 1 * (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - h₀ s =
          G.reward s a + (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - g s - h₀ s := by ring
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have h1γ : (1 - γ : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
    rw [bellmanStep_eq]
    have hsplit :
        ∑ s' : S, pmfToReal (G.trans s a) s' *
            (tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy - g s' / (1 - γ)) =
          (∑ s' : S, pmfToReal (G.trans s a) s' *
              tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) -
            g s / (1 - γ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div, hPg]
    rw [hsplit]
    field_simp [h1γ]
    ring
  have hmax_g : ∀ s a, G.isMax s = true → a ∈ G.avail s →
      (∑ s' : S, pmfToReal (G.trans s a) s' * g s') ≤ g s := by
    intro s a hs ha
    have hev : ∀ᶠ γ : ℝ in 𝓝[<] 1,
        (1 - γ) * (bellmanStep G γ
          (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) s a -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy) ≤ 0 := by
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      have hγ0 : 0 ≤ γ := le_trans hγ₀0 hlo.le
      have hfun : (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) =
          tbsgDiscValue G hγ0 hhi := funext (hopt γ hγ0 hhi hlo)
      rw [hfun, hopt γ hγ0 hhi hlo s]
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hhi) s
      have hstep : bellmanStep G γ (tbsgDiscValue G hγ0 hhi) s a ≤ tbsgDiscValue G hγ0 hhi s := by
        rw [← hfp, shapleyOp_of_isMax G γ _ s hs]; exact Finset.le_sup' _ ha
      exact mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hhi).le (sub_nonpos.mpr hstep)
    linarith [le_of_tendsto (hlim_gain s a) hev]
  have hmin_g : ∀ s b, G.isMax s = false → b ∈ G.avail s →
      g s ≤ (∑ s' : S, pmfToReal (G.trans s b) s' * g s') := by
    intro s b hs hb
    have hev : ∀ᶠ γ : ℝ in 𝓝[<] 1,
        0 ≤ (1 - γ) * (bellmanStep G γ
          (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) s b -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy) := by
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      have hγ0 : 0 ≤ γ := le_trans hγ₀0 hlo.le
      have hfun : (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) =
          tbsgDiscValue G hγ0 hhi := funext (hopt γ hγ0 hhi hlo)
      rw [hfun, hopt γ hγ0 hhi hlo s]
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hhi) s
      have hstep : tbsgDiscValue G hγ0 hhi s ≤ bellmanStep G γ (tbsgDiscValue G hγ0 hhi) s b := by
        rw [← hfp, shapleyOp_of_isMin G γ _ s hs]
        exact Finset.inf'_le _ hb
      exact mul_nonneg (sub_pos.mpr hhi).le (sub_nonneg.mpr hstep)
    linarith [ge_of_tendsto (hlim_gain s b) hev]
  have hown_eq : ∀ s,
      (∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σs πs s)) s' * g s') = g s ∧
      G.reward s (tbsgPureAction G σs πs s) +
        ∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σs πs s)) s' * h₀ s' = g s + h₀ s := by
    intro s
    have hev0 : ∀ᶠ γ : ℝ in 𝓝[<] 1,
        bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy)
          s (tbsgPureAction G σs πs s) -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy = 0 := by
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      have hlin := purePos_discValue_linear_eq G (le_trans hγ₀0 hlo.le) hhi σs πs
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hlin
      have hlin_s := congrFun hlin s
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        purePosTransMatrix_apply, purePosRewardVec_apply] at hlin_s
      rw [bellmanStep_eq]; linarith
    have hg_eq : (∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σs πs s)) s' * g s') = g s := by
      have h0 : Tendsto (fun γ : ℝ ↦ (1 - γ) * (bellmanStep G γ
          (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy)
          s (tbsgPureAction G σs πs s) -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy)) (𝓝[<] 1) (𝓝 0) :=
        tendsto_const_nhds.congr' (hev0.mono fun γ hγ ↦ by simp [hγ])
      have := tendsto_nhds_unique (hlim_gain s (tbsgPureAction G σs πs s)) h0
      linarith
    have hh_eq : G.reward s (tbsgPureAction G σs πs s) +
        ∑ s' : S, pmfToReal (G.trans s (tbsgPureAction G σs πs s)) s' * h₀ s' = g s + h₀ s := by
      have h0 : Tendsto (fun γ : ℝ ↦ bellmanStep G γ
          (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy)
          s (tbsgPureAction G σs πs s) -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy) (𝓝[<] 1) (𝓝 0) :=
        tendsto_const_nhds.congr' (hev0.mono fun γ hγ ↦ hγ.symm)
      have := tendsto_nhds_unique (hlim_bias s (tbsgPureAction G σs πs s) hg_eq) h0
      linarith
    exact ⟨hg_eq, hh_eq⟩
  have hmax_h0 : ∀ s a, G.isMax s = true → a ∈ G.avail s →
      (∑ s' : S, pmfToReal (G.trans s a) s' * g s') = g s →
      G.reward s a + ∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s' ≤ g s + h₀ s := by
    intro s a hs ha hPg
    have hev : ∀ᶠ γ : ℝ in 𝓝[<] 1,
        bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) s a -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy ≤ 0 := by
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      have hγ0 : 0 ≤ γ := le_trans hγ₀0 hlo.le
      have hfun : (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) =
          tbsgDiscValue G hγ0 hhi := funext (hopt γ hγ0 hhi hlo)
      rw [hfun, hopt γ hγ0 hhi hlo s]
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hhi) s
      have hstep : bellmanStep G γ (tbsgDiscValue G hγ0 hhi) s a ≤ tbsgDiscValue G hγ0 hhi s := by
        rw [← hfp, shapleyOp_of_isMax G γ _ s hs]; exact Finset.le_sup' _ ha
      linarith
    linarith [le_of_tendsto (hlim_bias s a hPg) hev]
  have hmin_h0 : ∀ s b, G.isMax s = false → b ∈ G.avail s →
      (∑ s' : S, pmfToReal (G.trans s b) s' * g s') = g s →
      g s + h₀ s ≤ G.reward s b + ∑ s' : S, pmfToReal (G.trans s b) s' * h₀ s' := by
    intro s b hs hb hPg
    have hev : ∀ᶠ γ : ℝ in 𝓝[<] 1,
        0 ≤ bellmanStep G γ (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) s b -
          tbsgValDiscFrom G γ s σs.toMaxPolicy πs.toMinPolicy := by
      filter_upwards [eventually_Ioo_nhdsLT hγ₀1] with γ ⟨hlo, hhi⟩
      have hγ0 : 0 ≤ γ := le_trans hγ₀0 hlo.le
      have hfun : (fun s' ↦ tbsgValDiscFrom G γ s' σs.toMaxPolicy πs.toMinPolicy) =
          tbsgDiscValue G hγ0 hhi := funext (hopt γ hγ0 hhi hlo)
      rw [hfun, hopt γ hγ0 hhi hlo s]
      have hfp := congrFun (shapleyOp_tbsgDiscValue G hγ0 hhi) s
      have hstep : tbsgDiscValue G hγ0 hhi s ≤ bellmanStep G γ (tbsgDiscValue G hγ0 hhi) s b := by
        rw [← hfp, shapleyOp_of_isMin G γ _ s hs]
        exact Finset.inf'_le _ hb
      linarith
    linarith [ge_of_tendsto (hlim_bias s b hPg) hev]
  let gap (p : S × A) : ℝ :=
    let Δg := |(∑ s' : S, pmfToReal (G.trans p.1 p.2) s' * g s') - g p.1|
    let Δh := |G.reward p.1 p.2 + (∑ s' : S, pmfToReal (G.trans p.1 p.2) s' * h₀ s') -
      g p.1 - h₀ p.1|
    if Δg = 0 then 0 else Δh / Δg
  let M : ℝ :=
    Finset.univ.sup' ⟨(G.init, (G.avail_nonempty G.init).choose), Finset.mem_univ _⟩ gap
  have hM_ge : ∀ s a, gap (s, a) ≤ M :=
    fun s a ↦ Finset.le_sup' (f := gap) (Finset.mem_univ (s, a))
  let h : S → ℝ := fun s ↦ h₀ s + M * g s
  have hshift_eq : ∀ s a,
      G.reward s a + (∑ s' : S, pmfToReal (G.trans s a) s' * h s') - g s - h s =
        (G.reward s a + (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - g s - h₀ s) +
          M * ((∑ s' : S, pmfToReal (G.trans s a) s' * g s') - g s) := by
    intro s a
    simp only [h, mul_add, Finset.sum_add_distrib]
    have : ∑ s' : S, pmfToReal (G.trans s a) s' * (M * g s') =
        M * ∑ s' : S, pmfToReal (G.trans s a) s' * g s' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this]; ring
  refine ⟨g, h, hg_val, ?_, ?_, ?_, ?_⟩
  · intro s a hs ha
    have hgle := hmax_g s a hs ha
    refine ⟨hgle, ?_⟩
    rcases eq_or_lt_of_le hgle with hge | hglt
    · have h0 := hmax_h0 s a hs ha hge
      have hsh := hshift_eq s a
      rw [hge, sub_self, mul_zero, add_zero] at hsh
      linarith
    · have hΔg_pos : 0 < g s - ∑ s' : S, pmfToReal (G.trans s a) s' * g s' := by linarith
      have hΔg_abs : |(∑ s' : S, pmfToReal (G.trans s a) s' * g s') - g s| =
          g s - ∑ s' : S, pmfToReal (G.trans s a) s' * g s' := by
        rw [abs_of_neg (by linarith)]; ring
      have hMg : |G.reward s a + (∑ s' : S, pmfToReal (G.trans s a) s' * h₀ s') - g s - h₀ s| ≤
          M * (g s - ∑ s' : S, pmfToReal (G.trans s a) s' * g s') := by
        have h1 := hM_ge s a
        simp only [gap, hΔg_abs, hΔg_pos.ne', ↓reduceIte] at h1
        exact (div_le_iff₀ hΔg_pos).mp h1
      have h2 := (abs_le.mp hMg).2
      have h3 := hshift_eq s a
      linarith
  · intro s hs
    have hact : tbsgPureAction G σs πs s = σs.act s hs := tbsgPureAction_of_isMax G σs πs s hs
    obtain ⟨hg1, hh1⟩ := hown_eq s
    rw [hact] at hg1 hh1
    refine ⟨hg1, ?_⟩
    have hsh := hshift_eq s (σs.act s hs)
    rw [hg1, sub_self, mul_zero, add_zero] at hsh
    linarith
  · intro s b hs hb
    have hgge := hmin_g s b hs hb
    refine ⟨hgge, ?_⟩
    rcases eq_or_lt_of_le hgge with hge | hglt
    · have h0 := hmin_h0 s b hs hb hge.symm
      have hsh := hshift_eq s b
      rw [← hge, sub_self, mul_zero, add_zero] at hsh
      linarith
    · have hΔg_pos : 0 < (∑ s' : S, pmfToReal (G.trans s b) s' * g s') - g s := by linarith
      have hΔg_abs : |(∑ s' : S, pmfToReal (G.trans s b) s' * g s') - g s| =
          (∑ s' : S, pmfToReal (G.trans s b) s' * g s') - g s := abs_of_pos hΔg_pos
      have hMg : |G.reward s b + (∑ s' : S, pmfToReal (G.trans s b) s' * h₀ s') - g s - h₀ s| ≤
          M * ((∑ s' : S, pmfToReal (G.trans s b) s' * g s') - g s) := by
        have h1 := hM_ge s b
        simp only [gap, hΔg_abs, hΔg_pos.ne', ↓reduceIte] at h1
        exact (div_le_iff₀ hΔg_pos).mp h1
      have h2 := (abs_le.mp hMg).1
      have h3 := hshift_eq s b
      linarith
  · intro s hs
    have hact : tbsgPureAction G σs πs s = πs.act s hs := tbsgPureAction_of_isMin G σs πs s hs
    obtain ⟨hg1, hh1⟩ := hown_eq s
    rw [hact] at hg1 hh1
    refine ⟨hg1, ?_⟩
    have hsh := hshift_eq s (πs.act s hs)
    rw [hg1, sub_self, mul_zero, add_zero] at hsh
    linarith

end BlackwellLaurent

end Papers.arxiv_2312_13912
