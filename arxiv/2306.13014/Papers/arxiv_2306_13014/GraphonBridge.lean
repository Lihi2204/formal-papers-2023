module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.Combinatorics.DenseGraphLimits.GraphonSpace.Compact
import TauCeti.Combinatorics.DenseGraphLimits.Sampling.AlmostSure.CutDistance
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Graphon Variational Representation of Maximum Induced Density

This module proves the graphon-variational characterization of the maximum achievable induced
`F`-density $I(F, p)$ in *The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`).
Combining almost-sure cut-distance convergence of `W`-random graphs
(`TauCeti.DenseGraphLimits.infiniteSampleLaw_ae_tendsto_cutDist`), quantitative $O(1/m)$
comparison bounds between finite induced copy density `inducedCopyDensity` and the graphon
induced density `indHomDensity` of `finiteGraphGraphon G`, and Lovász–Szegedy compactness of
`GraphonSpaceI`, we establish an exact equivalence between achievable induced densities at edge
density $p$ and pairs `(W.edgeDensity, indHomDensity F W)` realized by unit-interval graphons `W`.

## Main declarations

- `Papers.arxiv_2306_13014.inducedCopyDensity_top_fin_two`: identification of the induced copy
  density of $K_2$ with `edgeDensityFin`.
- `Papers.arxiv_2306_13014.abs_inducedCopyDensity_sub_indHomDensity_finiteGraphGraphon_le`,
  `Papers.arxiv_2306_13014.abs_edgeDensityFin_sub_edgeDensity_finiteGraphGraphon_le`:
  quantitative $O(1/m)$ error bounds comparing finite-graph induced copy and edge densities with
  the graphon densities of the associated step graphon `finiteGraphGraphon G`.
- `Papers.arxiv_2306_13014.tendsto_inducedCopyDensity_of_tendsto_cutDist`,
  `Papers.arxiv_2306_13014.tendsto_edgeDensityFin_of_tendsto_cutDist`: convergence of
  finite-graph induced copy and edge densities along any sequence of finite graphs converging in
  cut distance to a unit-interval graphon `W`.
- `Papers.arxiv_2306_13014.isAchievableInducedDensity_iff_exists_fintype`,
  `Papers.arxiv_2306_13014.isAchievableInducedDensity_of_graphon`,
  `Papers.arxiv_2306_13014.exists_graphon_of_isAchievableInducedDensity`,
  `Papers.arxiv_2306_13014.isAchievableInducedDensity_iff_exists_graphon`: exact
  characterization of achievable pairs `(p, y)` as pairs `(W.edgeDensity, indHomDensity F W)`
  over unit-interval graphons `W`.
- `Papers.arxiv_2306_13014.bddAbove_isAchievableInducedDensity`,
  `Papers.arxiv_2306_13014.maxInducedDensityAtEdgeDensity_eq_sSup_graphon`,
  `Papers.arxiv_2306_13014.indHomDensity_le_maxInducedDensityAtEdgeDensity`,
  `Papers.arxiv_2306_13014.randInducedDensity_le_maxInducedDensityAtEdgeDensity`,
  `Papers.arxiv_2306_13014.randInducedDensity_lt_maxInducedDensity_of_exists_graphon`:
  the variational formula $I(F, p) = \sup_W \{ \rho_F(W) : \rho(W) = p \}$, the random baseline
  inequality $\mathrm{rand}(F, p) \le I(F, p)$, and strict beating via a single witness graphon.

## Source correspondence

- Section 1 (`main.tex`, lines 153–193):
  - $I(F, p)$ over arbitrary finite vertex types -> `isAchievableInducedDensity_iff_exists_fintype`
  - $\mathrm{rand}(F, p) \le I(F, p)$ -> `randInducedDensity_le_maxInducedDensityAtEdgeDensity`
  - `\label{fact:graphons}` -> `isAchievableInducedDensity_iff_exists_graphon`,
    `maxInducedDensityAtEdgeDensity_eq_sSup_graphon`
  - Reduction of `\label{thm:main}` to `\label{thm:main-local}` ->
    `randInducedDensity_lt_maxInducedDensity_of_exists_graphon`

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits TauCeti.unitInterval

open scoped Topology unitInterval

namespace Papers.arxiv_2306_13014

section DensityEstimates

variable {V : Type*} [Fintype V]

/-- The induced copy density of $K_2$ in a finite simple graph `G` equals its edge density
`edgeDensityFin G`. -/
theorem inducedCopyDensity_top_fin_two {W : Type*} [Fintype W] (G : SimpleGraph W) :
    inducedCopyDensity (⊤ : SimpleGraph (Fin 2)) G = edgeDensityFin G := by
  rw [inducedCopyDensity_def, inducedCopyCount_def, edgeDensityFin_eq_injHomDensity_top_fin_two,
    injHomDensity_def]
  congr 2
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨f.toHom, f.injective⟩
      invFun := fun φ ↦
        { toFun := φ.1
          inj' := φ.2
          map_rel_iff' := fun {u v} ↦
            ⟨fun h ↦ by
              have hne : φ.1 u ≠ φ.1 v := G.ne_of_adj h
              exact fun huv ↦ hne (congrArg φ.1 huv),
            fun h ↦ φ.1.map_rel' h⟩ }
      left_inv := fun f ↦ by ext v; rfl
      right_inv := fun φ ↦ by ext v; rfl }

private theorem one_sub_descFactorial_div_pow_le {m : ℕ} (hm : 0 < m) :
    ∀ {k : ℕ}, k ≤ m →
      1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k ≤ (k.choose 2 : ℝ) / (m : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hih := one_sub_descFactorial_div_pow_le hm (Nat.le_of_succ_le hk)
    set x : ℝ := (m.descFactorial k : ℝ) / (m : ℝ) ^ k
    have hx_le : x ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast Nat.descFactorial_le_pow m k
    have hstep : (m.descFactorial (k + 1) : ℝ) / (m : ℝ) ^ (k + 1) =
        (1 - (k : ℝ) / m) * x := by
      dsimp only [x]
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hk), pow_succ']
      field_simp [hmR.ne']
    have hchoose : ((k + 1).choose 2 : ℝ) = (k.choose 2 : ℝ) + (k : ℝ) := by
      have : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
      rw [this, Nat.choose_one_right]
      push_cast
      ring
    rw [hstep, hchoose, add_div]
    have hmul : (k : ℝ) / m * x ≤ (k : ℝ) / m := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
      simpa using mul_le_mul_of_nonneg_left hx_le hk0
    linarith

private theorem indHomIntegrand_finiteGraphGraphon [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (x : V → I) :
    indHomIntegrand F (finiteGraphGraphon G) x =
      if ∀ a b : V, a ≠ b →
          (F.Adj a b ↔
            G.Adj ⟨cellIdx m (x a), cellIdx_lt hm (x a)⟩
              ⟨cellIdx m (x b), cellIdx_lt hm (x b)⟩) then
        (1 : ℝ)
      else 0 := by
  rw [indHomIntegrand_eq_prod_edgeFinset_top]
  by_cases hall : ∀ a b : V, a ≠ b →
      (F.Adj a b ↔
        G.Adj ⟨cellIdx m (x a), cellIdx_lt hm (x a)⟩
          ⟨cellIdx m (x b), cellIdx_lt hm (x b)⟩)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    refine Finset.prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using he
      have hiff := hall a b hab
      rw [edgeFactor_mk, finiteGraphGraphon_apply_fin G hm]
      by_cases hF : F.Adj a b
      · have hG : G.Adj ⟨cellIdx m (x a), cellIdx_lt hm (x a)⟩
            ⟨cellIdx m (x b), cellIdx_lt hm (x b)⟩ := hiff.mp hF
        simp [SimpleGraph.mem_edgeFinset, hF, hG]
      · have hG : ¬ G.Adj ⟨cellIdx m (x a), cellIdx_lt hm (x a)⟩
            ⟨cellIdx m (x b), cellIdx_lt hm (x b)⟩ := mt hiff.mpr hF
        simp [SimpleGraph.mem_edgeFinset, hF, hG]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    obtain ⟨a, b, hab, hne⟩ := hall
    have hmem : s(a, b) ∈ (⊤ : SimpleGraph V).edgeFinset := by simp [hab]
    refine Finset.prod_eq_zero hmem ?_
    rw [edgeFactor_mk, finiteGraphGraphon_apply_fin G hm]
    rcases hne with ⟨hF, hG⟩ | ⟨hF, hG⟩ <;>
      simp [SimpleGraph.mem_edgeFinset, hF, hG]

private theorem indHomDensity_finiteGraphGraphon_eq [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    indHomDensity F (finiteGraphGraphon G) =
      (#(Finset.univ.filter fun ψ : V → Fin m ↦
          ∀ a b : V, a ≠ b → (F.Adj a b ↔ G.Adj (ψ a) (ψ b))) : ℝ) /
        ((m : ℝ) ^ Fintype.card V) := by
  rw [indHomDensity_def]
  let f : (V → ℕ) → ℝ := fun c ↦
    if hc : ∀ v, c v < m then
      if ∀ a b : V, a ≠ b → (F.Adj a b ↔ G.Adj ⟨c a, hc a⟩ ⟨c b, hc b⟩) then 1 else 0
    else 0
  have hint : (fun x : V → I ↦ indHomIntegrand F (finiteGraphGraphon G) x) =
      fun x : V → I ↦ f (fun v ↦ cellIdx m (x v)) := by
    funext x
    rw [indHomIntegrand_finiteGraphGraphon F hm G x]
    dsimp only [f]
    exact (dite_eq_left_iff.mpr fun h ↦ absurd (fun v ↦ cellIdx_lt hm (x v)) h).symm
  rw [hint, integral_pi_comp_cellIdx_eq_inv_smul_sum hm f, smul_eq_mul, inv_mul_eq_div]
  congr 1
  have hsum :
      (∑ ψ : V → Fin m, f (fun v ↦ (ψ v : ℕ))) =
        ∑ ψ : V → Fin m,
          if ∀ a b : V, a ≠ b → (F.Adj a b ↔ G.Adj (ψ a) (ψ b)) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp [f]
  convert hsum.trans (by rw [Finset.sum_boole])

private theorem card_filter_adjIff_and_injective [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    #((Finset.univ.filter fun ψ : V → Fin m ↦
          ∀ a b : V, a ≠ b → (F.Adj a b ↔ G.Adj (ψ a) (ψ b))).filter
        Function.Injective) =
      inducedCopyCount F G := by
  rw [inducedCopyCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ψ ↦
        { toFun := ψ.1
          inj' := (Finset.mem_filter.mp ψ.2).2
          map_rel_iff' := fun {a b} ↦ by
            by_cases hab : a = b
            · subst hab; simp
            · exact ((Finset.mem_filter.mp (Finset.mem_filter.mp ψ.2).1).2 a b hab).symm }
      invFun := fun f ↦
        ⟨f, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b _ ↦ f.map_rel_iff.symm⟩,
            f.injective⟩⟩
      left_inv := fun ψ ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl }

private theorem card_filter_not_injective [DecidableEq V] {m : ℕ} :
    #(Finset.univ.filter fun ψ : V → Fin m ↦ ¬ Function.Injective ψ) =
      m ^ Fintype.card V - m.descFactorial (Fintype.card V) := by
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (V → Fin m))) (p := Function.Injective)
  have huniv : #(Finset.univ : Finset (V → Fin m)) = m ^ Fintype.card V := by
    simp [Fintype.card_fin]
  have hinj : #(Finset.univ.filter fun ψ : V → Fin m ↦ Function.Injective ψ) =
      m.descFactorial (Fintype.card V) := by
    have heq : {ψ : V → Fin m // Function.Injective ψ} ≃ (V ↪ Fin m) :=
      { toFun := fun ψ ↦ ⟨ψ.1, ψ.2⟩
        invFun := fun e ↦ ⟨e, e.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    calc
      #(Finset.univ.filter fun ψ : V → Fin m ↦ Function.Injective ψ)
          = Fintype.card {ψ : V → Fin m // Function.Injective ψ} := by
            rw [Fintype.card_subtype]
      _ = Fintype.card (V ↪ Fin m) := Fintype.card_congr heq
      _ = m.descFactorial (Fintype.card V) := by
            rw [Fintype.card_embedding_eq, Fintype.card_fin]
  rw [huniv, hinj] at hadd
  omega

/-- Quantitative $O(1/m)$ bound comparing finite induced copy density with `indHomDensity`
of `finiteGraphGraphon G` when `0 < m`. -/
theorem abs_inducedCopyDensity_sub_indHomDensity_finiteGraphGraphon_le (F : SimpleGraph V)
    {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) :
    |inducedCopyDensity F G - indHomDensity F (finiteGraphGraphon G)| ≤
      ((Fintype.card V).choose 2 : ℝ) / (m : ℝ) := by
  classical
  set k := Fintype.card V
  by_cases hkm : k ≤ m
  · rw [inducedCopyDensity_def, Fintype.card_fin, indHomDensity_finiteGraphGraphon_eq F hm G]
    set S := Finset.univ.filter fun ψ : V → Fin m ↦
      ∀ a b : V, a ≠ b → (F.Adj a b ↔ G.Adj (ψ a) (ψ b))
    have hsplit : #S = inducedCopyCount F G + #(S.filter fun ψ ↦ ¬ Function.Injective ψ) := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := Function.Injective)
      rw [card_filter_adjIff_and_injective F G] at h
      exact h.symm
    have hnoninj : #(S.filter fun ψ ↦ ¬ Function.Injective ψ) ≤ m ^ k - m.descFactorial k := by
      calc
        #(S.filter fun ψ ↦ ¬ Function.Injective ψ)
            ≤ #(Finset.univ.filter fun ψ : V → Fin m ↦ ¬ Function.Injective ψ) := by
              refine Finset.card_le_card fun ψ hψ ↦ ?_
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2⟩
        _ = m ^ k - m.descFactorial k := card_filter_not_injective
    set a : ℝ := (inducedCopyCount F G : ℝ)
    set b : ℝ := (#(S.filter fun ψ ↦ ¬ Function.Injective ψ) : ℝ)
    set D : ℝ := (m.descFactorial k : ℝ)
    set M : ℝ := ((m : ℝ) ^ k)
    have hDpos : 0 < D := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkm)
    have hDleM : D ≤ M := by
      dsimp only [D, M]
      exact_mod_cast Nat.descFactorial_le_pow m k
    have hMpos : 0 < M := lt_of_lt_of_le hDpos hDleM
    have ha_nonneg : 0 ≤ a := Nat.cast_nonneg _
    have ha_le : a ≤ D := by
      have h := inducedCopyCount_le_descFactorial F G
      simpa [Fintype.card_fin, k, a, D] using (Nat.cast_le (α := ℝ)).mpr h
    have hb_nonneg : 0 ≤ b := Nat.cast_nonneg _
    have hb_le : b ≤ M - D := by
      have hle := Nat.descFactorial_le_pow m k
      have hcast : ((m ^ k - m.descFactorial k : ℕ) : ℝ) = M - D := by
        rw [Nat.cast_sub hle]; simp [M, D]
      rw [← hcast]
      exact Nat.cast_le.mpr hnoninj
    have hS_cast : (#S : ℝ) = a + b := by
      rw [hsplit, Nat.cast_add]
    rw [hS_cast]
    have habs : |a / D - (a + b) / M| ≤ 1 - D / M := by
      rw [abs_sub_le_iff]
      constructor
      · have h1 : a / D - (a + b) / M ≤ a / D - a / M := by
          have : a / M ≤ (a + b) / M := by gcongr; linarith
          linarith
        have h2 : a / D - a / M = (a / D) * (1 - D / M) := by
          field_simp [hDpos.ne', hMpos.ne']
        have h3 : a / D ≤ 1 := div_le_one_of_le₀ ha_le hDpos.le
        have h4 : 0 ≤ 1 - D / M := sub_nonneg.mpr (div_le_one_of_le₀ hDleM hMpos.le)
        nlinarith
      · have h1 : (a + b) / M - a / D = b / M + a * (1 / M - 1 / D) := by
          field_simp [hDpos.ne', hMpos.ne']
          ring
        have h2 : a * (1 / M - 1 / D) ≤ 0 := by
          refine mul_nonpos_of_nonneg_of_nonpos ha_nonneg ?_
          rw [sub_nonpos]
          exact one_div_le_one_div_of_le hDpos hDleM
        have h3 : b / M ≤ (M - D) / M := div_le_div_of_nonneg_right hb_le hMpos.le
        have h4 : (M - D) / M = 1 - D / M := by
          field_simp [hMpos.ne']
        linarith
    exact habs.trans (one_sub_descFactorial_div_pow_le hm hkm)
  · have hmk : m < k := Nat.lt_of_not_ge hkm
    have habs : |inducedCopyDensity F G - indHomDensity F (finiteGraphGraphon G)| ≤ 1 := by
      have h1 := inducedCopyDensity_nonneg F G
      have h2 := inducedCopyDensity_le_one F G
      have h3 := indHomDensity_nonneg F (finiteGraphGraphon G)
      have h4 := indHomDensity_le_one F (finiteGraphGraphon G)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hm_le : m ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have h2k : 2 ≤ k := by omega
      have hmul : 2 * m ≤ k * (k - 1) := by
        calc
          2 * m ≤ 2 * (k - 1) := by omega
          _ ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) h2k
      omega
    have hone_le : (1 : ℝ) ≤ (k.choose 2 : ℝ) / (m : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hm)]
      exact_mod_cast hm_le
    exact habs.trans hone_le

/-- Quantitative $O(1/m)$ bound comparing finite edge density with the graphon edge density of
`finiteGraphGraphon G` when `0 < m`. -/
theorem abs_edgeDensityFin_sub_edgeDensity_finiteGraphGraphon_le {m : ℕ} (hm : 0 < m)
    (G : SimpleGraph (Fin m)) :
    |edgeDensityFin G - (finiteGraphGraphon G).edgeDensity| ≤ 1 / (m : ℝ) := by
  rw [Graphon.edgeDensity_def, ← indHomDensity_top (finiteGraphGraphon G),
    ← inducedCopyDensity_top_fin_two G]
  simpa [Fintype.card_fin] using
    abs_inducedCopyDensity_sub_indHomDensity_finiteGraphGraphon_le
      (⊤ : SimpleGraph (Fin 2)) hm G

/-- If `n k → ∞` and `cutDist (finiteGraphGraphon (G k)) W → 0` for a unit-interval graphon `W`,
then `inducedCopyDensity F (G k) → indHomDensity F W`. -/
theorem tendsto_inducedCopyDensity_of_tendsto_cutDist (F : SimpleGraph V) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (G : ∀ k, SimpleGraph (Fin (n k)))
    (W : Graphon I (volume : Measure I))
    (hcut : Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k)) W) atTop (𝓝 0)) :
    Tendsto (fun k ↦ inducedCopyDensity F (G k)) atTop (𝓝 (indHomDensity F W)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℝ := ((Fintype.card V).choose 2 : ℝ)
  have h1 : Tendsto (fun k ↦ c / (n k : ℝ)) atTop (𝓝 0) := by
    have hnR : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    simpa using tendsto_const_nhds.div_atTop hnR
  have h2 : Tendsto (fun k ↦ c * cutDist (finiteGraphGraphon (G k)) W) atTop (𝓝 0) := by
    simpa using hcut.const_mul c
  have hsum : Tendsto (fun k ↦ c / (n k : ℝ) + c * cutDist (finiteGraphGraphon (G k)) W)
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  rw [Real.norm_eq_abs]
  calc
    |inducedCopyDensity F (G k) - indHomDensity F W|
        ≤ |inducedCopyDensity F (G k) - indHomDensity F (finiteGraphGraphon (G k))| +
          |indHomDensity F (finiteGraphGraphon (G k)) - indHomDensity F W| :=
          abs_sub_le _ _ _
    _ ≤ c / (n k : ℝ) + c * cutDist (finiteGraphGraphon (G k)) W :=
          add_le_add
            (abs_inducedCopyDensity_sub_indHomDensity_finiteGraphGraphon_le F hk (G k))
            (abs_indHomDensity_sub_le_cutDist F (finiteGraphGraphon (G k)) W)

/-- If `n k → ∞` and `cutDist (finiteGraphGraphon (G k)) W → 0` for a unit-interval graphon `W`,
then `edgeDensityFin (G k) → W.edgeDensity`. -/
theorem tendsto_edgeDensityFin_of_tendsto_cutDist {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (G : ∀ k, SimpleGraph (Fin (n k))) (W : Graphon I (volume : Measure I))
    (hcut : Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G k)) W) atTop (𝓝 0)) :
    Tendsto (fun k ↦ edgeDensityFin (G k)) atTop (𝓝 W.edgeDensity) := by
  rw [Graphon.edgeDensity_def, ← indHomDensity_top W]
  simpa only [inducedCopyDensity_top_fin_two] using
    tendsto_inducedCopyDensity_of_tendsto_cutDist (⊤ : SimpleGraph (Fin 2)) hn G W hcut

end DensityEstimates

section VariationalEquivalence

variable {V : Type*} [Fintype V]

/-- Equivalence lemma: `IsAchievableInducedDensity` is unchanged when quantifying over arbitrary
sequences of finite vertex types `(W_k : Type u)` with `[Fintype (W_k)]`. -/
theorem isAchievableInducedDensity_iff_exists_fintype.{u}
    (F : SimpleGraph V) (p y : ℝ) :
    IsAchievableInducedDensity F p y ↔
      ∃ (W : ℕ → Type u) (_ : ∀ k, Fintype (W k)) (G : ∀ k, SimpleGraph (W k)),
        Tendsto (fun k ↦ Fintype.card (W k)) atTop atTop ∧
        Tendsto (fun k ↦ edgeDensityFin (G k)) atTop (𝓝 p) ∧
        Tendsto (fun k ↦ inducedCopyDensity F (G k)) atTop (𝓝 y) := by
  rw [isAchievableInducedDensity_def]
  constructor
  · rintro ⟨n, G, hn, hedge, hind⟩
    refine ⟨fun k ↦ ULift.{u} (Fin (n k)), fun k ↦ inferInstance,
      fun k ↦ (G k).comap ULift.down, by simpa [Fintype.card_ulift, Fintype.card_fin] using hn,
      ?_, ?_⟩
    · convert hedge using 2 with k
      exact edgeDensityFin_eq_of_iso (Iso.comap Equiv.ulift (G k))
    · convert hind using 2 with k
      exact inducedCopyDensity_eq_of_iso Iso.refl (Iso.comap Equiv.ulift (G k))
  · rintro ⟨W, hW, G, hn, hedge, hind⟩
    refine ⟨fun k ↦ Fintype.card (W k),
      fun k ↦ (G k).comap (Fintype.equivFin (W k)).symm, hn, ?_, ?_⟩
    · convert hedge using 2 with k
      exact edgeDensityFin_eq_of_iso (Iso.comap (Fintype.equivFin (W k)).symm (G k))
    · convert hind using 2 with k
      exact inducedCopyDensity_eq_of_iso Iso.refl
        (Iso.comap (Fintype.equivFin (W k)).symm (G k))

/-- Every unit-interval graphon `W` realizes `(W.edgeDensity, indHomDensity F W)` as an achievable
finite-graph density pair, witnessed almost surely by the growing finite windows of the
`W`-random graph `infiniteSampleLaw W`. -/
theorem isAchievableInducedDensity_of_graphon (F : SimpleGraph V)
    (W : Graphon I (volume : Measure I)) :
    IsAchievableInducedDensity F W.edgeDensity (indHomDensity F W) := by
  obtain ⟨G, hcut⟩ := (infiniteSampleLaw_ae_tendsto_cutDist W).exists
  have hn : Tendsto (fun k : ℕ ↦ k) atTop atTop := tendsto_id
  rw [isAchievableInducedDensity_def]
  exact ⟨fun k ↦ k, fun k ↦ G.restrictFin k, hn,
    tendsto_edgeDensityFin_of_tendsto_cutDist hn (fun k ↦ G.restrictFin k) W hcut,
    tendsto_inducedCopyDensity_of_tendsto_cutDist F hn (fun k ↦ G.restrictFin k) W hcut⟩

/-- Every achievable density pair `(p, y)` arises from a unit-interval graphon `W` with
`W.edgeDensity = p` and `indHomDensity F W = y`, by Lovász–Szegedy compactness of
`GraphonSpaceI`. -/
theorem exists_graphon_of_isAchievableInducedDensity (F : SimpleGraph V) {p y : ℝ}
    (h : IsAchievableInducedDensity F p y) :
    ∃ W : Graphon I (volume : Measure I), W.edgeDensity = p ∧ indHomDensity F W = y := by
  rw [isAchievableInducedDensity_def] at h
  obtain ⟨n, G, hn, hedge, hind⟩ := h
  let seq : ℕ → GraphonSpaceI := fun k ↦ SeparationQuotient.mk (finiteGraphGraphon (G k))
  obtain ⟨q, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (seq k))
  obtain ⟨W, rfl⟩ := SeparationQuotient.surjective_mk q
  have hcut : Tendsto (fun k ↦ cutDist (finiteGraphGraphon (G (φ k))) W) atTop (𝓝 0) := by
    have hdist := tendsto_iff_dist_tendsto_zero.mp hlim
    simpa only [Function.comp_apply, seq, dist_graphonSpace_mk_mk] using hdist
  have hnφ : Tendsto (n ∘ φ) atTop atTop := hn.comp hφ.tendsto_atTop
  have hedgeW := tendsto_edgeDensityFin_of_tendsto_cutDist hnφ (fun k ↦ G (φ k)) W hcut
  have hindW := tendsto_inducedCopyDensity_of_tendsto_cutDist F hnφ (fun k ↦ G (φ k)) W hcut
  exact ⟨W, tendsto_nhds_unique hedgeW (hedge.comp hφ.tendsto_atTop),
    tendsto_nhds_unique hindW (hind.comp hφ.tendsto_atTop)⟩

/-- Exact graphon characterization of `IsAchievableInducedDensity`:
`IsAchievableInducedDensity F p y` holds if and only if there exists a unit-interval graphon `W`
with `W.edgeDensity = p` and `indHomDensity F W = y`. -/
theorem isAchievableInducedDensity_iff_exists_graphon (F : SimpleGraph V) (p y : ℝ) :
    IsAchievableInducedDensity F p y ↔
      ∃ W : Graphon I (volume : Measure I), W.edgeDensity = p ∧ indHomDensity F W = y :=
  ⟨exists_graphon_of_isAchievableInducedDensity F,
    fun ⟨W, hp, hy⟩ ↦ hp ▸ hy ▸ isAchievableInducedDensity_of_graphon F W⟩

/-- Every achievable induced density lies in `[0, 1]`; in particular `{y | IsAchievable...}` is
bounded above by `1`. -/
theorem bddAbove_isAchievableInducedDensity (F : SimpleGraph V) (p : ℝ) :
    BddAbove {y : ℝ | IsAchievableInducedDensity F p y} := by
  refine ⟨1, fun y hy ↦ ?_⟩
  obtain ⟨W, _, rfl⟩ := exists_graphon_of_isAchievableInducedDensity F hy
  exact indHomDensity_le_one F W

/-- **Graphon variational formula for $I(F, p)$**:
$$I(F, p) = \sup \{ \rho_F(W) \mid W : \mathrm{Graphon}(I, \mathrm{volume}),\ \rho(W) = p \}.$$ -/
theorem maxInducedDensityAtEdgeDensity_eq_sSup_graphon (F : SimpleGraph V) (p : ℝ) :
    maxInducedDensityAtEdgeDensity F p =
      sSup {y : ℝ | ∃ W : Graphon I (volume : Measure I),
        W.edgeDensity = p ∧ indHomDensity F W = y} := by
  rw [maxInducedDensityAtEdgeDensity_def]
  congr 1
  ext y
  exact isAchievableInducedDensity_iff_exists_graphon F p y

/-- Every unit-interval graphon `W` satisfies
$\rho_F(W) \le I(F, \rho(W))$. -/
theorem indHomDensity_le_maxInducedDensityAtEdgeDensity (F : SimpleGraph V)
    (W : Graphon I (volume : Measure I)) :
    indHomDensity F W ≤ maxInducedDensityAtEdgeDensity F W.edgeDensity := by
  rw [maxInducedDensityAtEdgeDensity_def]
  exact le_csSup (bddAbove_isAchievableInducedDensity F W.edgeDensity)
    (isAchievableInducedDensity_of_graphon F W)

/-- For every finite graph $F$ and $p \in [0, 1]$,
$\mathrm{rand}(F, p) \le I(F, p)$. -/
theorem randInducedDensity_le_maxInducedDensityAtEdgeDensity (F : SimpleGraph V)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    randInducedDensity F p ≤ maxInducedDensityAtEdgeDensity F p := by
  let pI : I := ⟨p, hp⟩
  have h := indHomDensity_le_maxInducedDensityAtEdgeDensity F
    (Graphon.const (volume : Measure I) pI)
  simpa [pI, indHomDensity_const_unitInterval, Graphon.edgeDensity_const] using h

/-- Reduction principle: to prove $I(F, p) > \mathrm{rand}(F, p)$, it suffices to exhibit a
unit-interval graphon `W` with `W.edgeDensity = p` and `indHomDensity F W > rand(F, p)`. -/
theorem randInducedDensity_lt_maxInducedDensity_of_exists_graphon (F : SimpleGraph V)
    {p : ℝ} (hW : ∃ W : Graphon I (volume : Measure I),
      W.edgeDensity = p ∧ randInducedDensity F p < indHomDensity F W) :
    randInducedDensity F p < maxInducedDensityAtEdgeDensity F p := by
  obtain ⟨W, hp, hlt⟩ := hW
  exact hlt.trans_le (hp ▸ indHomDensity_le_maxInducedDensityAtEdgeDensity F W)

end VariationalEquivalence

end Papers.arxiv_2306_13014

end
