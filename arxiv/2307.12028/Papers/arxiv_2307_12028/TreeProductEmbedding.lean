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

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.MinorFreeTreewidth
public import Papers.arxiv_2307_12028.TreePowerPartition

/-!
# Strong-Product Embeddings of Bounded-Treewidth and Minor-Free Graphs into Trees and Cliques

This module formalizes Lemma 2.1(i)–(ii), its literal-statement
refutations (`n ≥ s` counterexamples), and Corollary 2.2 from
Section 2 (`main.tex`, lines 408–431) of Draganić, Kaufmann, Munhá
Correia, Petrova, and Steiner, *Size-Ramsey numbers of structurally sparse graphs*
(`arXiv:2307.12028`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_12028.not_exists_embed_into_product_le_card_part_one`,
  `Papers.arxiv_2307_12028.not_exists_embed_into_product_le_card_part_two`.
* `Papers.arxiv_2307_12028.exists_tree_strongProd_of_treewidth_le_unclamped`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_treewidth_le`: Lemma 2.1(i).
* `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary_unclamped`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_hereditary_all_pos`: Lemma 2.1(ii).
* `Papers.arxiv_2307_12028.exists_tree_strongProd_of_isMinorClosedPred`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_isMinorClosedPred_maxDegree`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_of_isWagnerPlanar`,
  `Papers.arxiv_2307_12028.exists_tree_strongProd_cycleGraph_four`: Corollary 2.2.

## Formalization Notes

In `main.tex:414–415` (Lemma 2.1(i)–(ii)), the paper simultaneously asserts `n ≥ s` and
`s = Θ_Δ(t log n)` (resp. `s = Θ_{Δ,α}(t(n))`). As formalized in
`not_exists_embed_into_product_le_card_part_one` (`cycleGraph (2^k)`, `t = n - 1`) and
`not_exists_embed_into_product_le_card_part_two` (planar graphs, `t(x) = M √x`), `s ≤ n` fails
when `t log n` or `t(n)` exceeds `n` unless `s` is clamped to `n` (with `T` a 1-vertex tree when
`s ≥ n`), yielding `s = Θ_Δ(min(n, max(1, t log n)))` (resp. `Θ_{Δ,α}(min(n, max(1, t(n))))`)
and `|V(T)| = O_Δ(n / s)` unconditionally.
-/

public section

open scoped Finset Function SimpleGraph

namespace Papers.arxiv_2307_12028

/-! ### 4. Refutations and sharp repaired Lemma 2.1(i)–(ii) -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_rpow_div hx.le (ε := (1 / 2 : ℝ)) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h1; linarith

private lemma one_le_degree_bound_of_treePowerStepParam {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    1 + 2 ^ treePowerStepParam Δ ≤ 1 + 8 * Δ := by
  rw [treePowerStepParam_def]
  by_cases hlt : Real.logb 2 (Δ : ℝ) ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hlt]; norm_num; omega
  · push Not at hlt
    have hc1 : 1 ≤ ⌈Real.logb 2 (Δ : ℝ)⌉₊ := Nat.ceil_pos.mpr hlt
    have hlt_pow : (2 : ℝ) ^ ((⌈Real.logb 2 (Δ : ℝ)⌉₊ - 1 : ℕ) : ℝ) <
        (2 : ℝ) ^ Real.logb 2 (Δ : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_ceil.mp (by omega))
    rw [Real.rpow_natCast, Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr hΔ)] at hlt_pow
    have hpow_nat : 2 ^ (⌈Real.logb 2 (Δ : ℝ)⌉₊ - 1) < Δ := by exact_mod_cast hlt_pow
    rw [show ⌈Real.logb 2 (Δ : ℝ)⌉₊ + 2 = (⌈Real.logb 2 (Δ : ℝ)⌉₊ - 1) + 3 by omega, pow_add]
    omega

private noncomputable def treeProdBlockWidth (Δ : ℕ) : ℕ :=
  2 * 2 ^ (treePowerStepParam Δ / 2 + 1) * 2 ^ treePowerStepParam Δ

private lemma one_le_treeProdBlockWidth (Δ : ℕ) : 1 ≤ treeProdBlockWidth Δ := by
  have : 1 ≤ 2 ^ (treePowerStepParam Δ / 2 + 1) := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ treePowerStepParam Δ := Nat.one_le_two_pow
  dsimp [treeProdBlockWidth]; nlinarith

private lemma two_le_treeProdBlockWidth (Δ : ℕ) : 2 ≤ treeProdBlockWidth Δ := by
  have : 1 ≤ 2 ^ (treePowerStepParam Δ / 2 + 1) := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ treePowerStepParam Δ := Nat.one_le_two_pow
  dsimp [treeProdBlockWidth]; nlinarith

private noncomputable def treeProdConstFactor (Δ : ℕ) (η : ℝ) : ℝ :=
  (treeProdBlockWidth Δ : ℝ) * ((treePowerStepParam Δ : ℝ) * η * 2)

private lemma two_le_treeProdConstFactor (Δ : ℕ) {η : ℝ} (hη : 1 ≤ η) :
    2 ≤ treeProdConstFactor Δ η := by
  have hk : (2 : ℝ) ≤ (treePowerStepParam Δ : ℝ) := by exact_mod_cast two_le_treePowerStepParam Δ
  have hMk : (2 : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) := by exact_mod_cast two_le_treeProdBlockWidth Δ
  have h2 : (4 : ℝ) ≤ (treePowerStepParam Δ : ℝ) * η * 2 := by nlinarith
  dsimp [treeProdConstFactor]; nlinarith

private lemma embed_product_trivial_single_bag {V : Type*} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) (hd : 1 ≤ d) :
    ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ s = Fintype.card V ∧ T.IsTree ∧ T.maxDegree ≤ d ∧ (∀ u, T.degree u ≤ d) ∧
      (∀ u, (T.neighborSet u).ncard ≤ d) ∧ (m : ℝ) ≤ 1 ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  classical
  let e := Fintype.equivFin V
  have hmax : (⊥ : SimpleGraph (Fin 1)).maxDegree ≤ 1 :=
    SimpleGraph.maxDegree_le_of_forall_degree_le _ 1 fun _ ↦ by simp
  refine ⟨1, Fintype.card V, ⊥, inferInstance, le_rfl, rfl, SimpleGraph.IsTree.of_subsingleton,
    hmax.trans hd, fun _ ↦ by simp, fun _ ↦ by simp, (by norm_num : ((1 : ℕ) : ℝ) ≤ 1),
    ⟨⟨⟨fun v ↦ (0, e v), fun {u v} huv ↦ ?_⟩, fun u v h ↦ e.injective (Prod.ext_iff.mp h).2⟩⟩⟩
  rw [SimpleGraph.bot_strongProd_adj]; exact ⟨rfl, e.injective.ne (G.ne_of_adj huv)⟩

private lemma cycleGraph_ncard_neighborSet_le_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet v).ncard ≤ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [← (SimpleGraph.cycleGraph (m + 3)).coe_neighborFinset v, Set.ncard_coe_finset,
    SimpleGraph.card_neighborFinset_eq_degree]
  exact (SimpleGraph.cycleGraph_degree_three_le (n := m) (v := v)).le

private lemma two_pow_gt_mul_log {c : ℝ} (hc : 0 < c) (k : ℕ) (hk : ⌈4 / c⌉₊ + 2 ≤ k) :
    (2 ^ k : ℝ) < c * ((2 ^ k : ℝ) - 1) * Real.log (2 ^ k : ℝ) := by
  have hk2 : 2 ≤ k := by omega
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have h2k_ge4 : (4 : ℝ) ≤ (2 ^ k : ℝ) := by
    exact_mod_cast (by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2)
  have hhalf_le : (2 ^ k : ℝ) / 2 ≤ (2 ^ k : ℝ) - 1 := by linarith
  have hlog_ge : (k : ℝ) * (1 / 2) ≤ Real.log (2 ^ k : ℝ) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg k)
  have hk_gt : 4 / c < (k : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈4 / c⌉₊ < k))
  have hck : 1 < c * (k : ℝ) / 4 := by
    have : 4 < c * (k : ℝ) := by rwa [div_lt_iff₀ hc, mul_comm] at hk_gt
    linarith
  calc (2 ^ k : ℝ) = (2 ^ k : ℝ) * 1 := (mul_one _).symm
    _ < (2 ^ k : ℝ) * (c * (k : ℝ) / 4) := mul_lt_mul_of_pos_left hck h2k_pos
    _ = c * ((2 ^ k : ℝ) / 2) * ((k : ℝ) * (1 / 2)) := by ring
    _ ≤ c * ((2 ^ k : ℝ) - 1) * Real.log (2 ^ k : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hhalf_le hc.le) hlog_ge
        (mul_nonneg (Nat.cast_nonneg k) (by norm_num)) (mul_nonneg hc.le (by linarith))

/-- Refutation of literal `n ≥ s = Θ_Δ(t log n)` in Lemma 2.1(i) (`main.tex:414`): for `Δ = 2`,
no `c₁, c₂ > 0` can simultaneously ensure `s ≤ n` and `c₁ t log n ≤ s` for every `n`-vertex graph
of degree at most `2` and treewidth at most `t` (witnessed by `cycleGraph (2^k)`, `t = n - 1`). -/
theorem not_exists_embed_into_product_le_card_part_one :
    ¬ ∃ (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n t : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → 1 ≤ t →
        (∀ v, (G.neighborSet v).ncard ≤ 2) → G.treewidth ≤ t →
        ∃ s : ℕ, s ≤ n ∧ c₁ * (t : ℝ) * Real.log (n : ℝ) ≤ (s : ℝ) ∧
          (s : ℝ) ≤ c₂ * (t : ℝ) * Real.log (n : ℝ) := by
  rintro ⟨c₁, _, hc₁, _, h⟩
  let k := ⌈4 / c₁⌉₊ + 2; let n := 2 ^ k
  have hn3 : 3 ≤ n := by
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  let G := SimpleGraph.cycleGraph n
  have htw : G.treewidth ≤ n - 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using G.treewidth_le_natCard_sub_one
  obtain ⟨s, hs_le, hs_ge, _⟩ :=
    h n (n - 1) G (by omega) (by omega) (cycleGraph_ncard_neighborSet_le_two hn3) htw
  have hs_le_R : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs_ge
  have hlt := two_pow_gt_mul_log hc₁ k le_rfl
  have hn_eq : (n : ℝ) = (2 ^ k : ℝ) := by dsimp [n]; push_cast; rfl
  rw [← hn_eq] at hlt; linarith

/-- Refutation of literal `n ≥ s = Θ_{Δ,α}(t(n))` in Lemma 2.1(ii) (`main.tex:415`): for
`Δ = 2` and `α = 1/2`, no `c₁ > 0` depending solely on `(Δ, α)` ensures `s ≤ n` and
`c₁ t(n) ≤ s` for all `P` and monotone `t` with `t(x) ≥ c_log log x` and `t(λ x) ≤ λ^α t(x)`
(witnessed by `P = SimpleGraph.IsWagnerPlanar`, `G = cycleGraph 4`, `t(x) = M √x`). -/
theorem not_exists_embed_into_product_le_card_part_two :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (P : ∀ {X : Type}, SimpleGraph X → Prop) (t : ℝ → ℝ) (c_log : ℝ),
        (∀ ⦃X Y : Type⦄ [Finite X] [Finite Y] (H : SimpleGraph X) (G : SimpleGraph Y),
          P G → (∃ f : H →g G, Function.Injective f) → P H) →
        0 < c_log → (∀ ⦃x : ℝ⦄, 0 < x → 0 < t x) →
        (∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y) →
        (∀ ⦃x : ℝ⦄, 0 < x → c_log * Real.log x ≤ t x) →
        (∀ ⦃lam x : ℝ⦄, 0 < lam → 0 < x → t (lam * x) ≤ lam ^ (1 / 2 : ℝ) * t x) →
        (∀ {X : Type} [Finite X] (G : SimpleGraph X), P G → (G.treewidth : ℝ) ≤ t (Nat.card X)) →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → P G → (∀ v, (G.neighborSet v).ncard ≤ 2) →
          ∃ s : ℕ, s ≤ n ∧ c₁ * t (n : ℝ) ≤ (s : ℝ) := by
  rintro ⟨c₁, hc₁, h⟩
  obtain ⟨C₀, _, hC₀_tw⟩ := SimpleGraph.exists_treewidth_le_mul_sqrt_of_isWagnerPlanar.{0}
  let M : ℝ := max C₀ (3 / c₁)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < 3 / c₁) (le_max_right _ _)
  let t : ℝ → ℝ := fun x ↦ M * Real.sqrt x
  obtain ⟨s, hs_le, hs_ge⟩ := h SimpleGraph.IsWagnerPlanar t (M / 2)
    (fun _ _ _ _ _ _ hG ⟨f, hf⟩ ↦
      hG.of_isMinor (SimpleGraph.IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ f.map_adj hadj))
    (by positivity) (fun _ hx ↦ mul_pos hM_pos (Real.sqrt_pos.mpr hx))
    (fun _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hM_pos.le)
    (fun x hx ↦ (mul_le_mul_of_nonneg_left (log_le_two_sqrt hx) (by positivity)).trans_eq
      (by dsimp [t]; ring))
    (fun lam x hlam _ ↦ by
      dsimp only [t]; rw [Real.sqrt_mul hlam.le, Real.sqrt_eq_rpow]; exact le_of_eq (by ring))
    (fun G hG ↦ (hC₀_tw G hG).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _)))
    4 (SimpleGraph.cycleGraph 4) (by omega)
    (SimpleGraph.isWagnerPlanar_of_card_le_four _ (by simp))
    (cycleGraph_ncard_neighborSet_le_two (by omega))
  have hsqrt4 : (2 : ℝ) ≤ Real.sqrt 4 := Real.le_sqrt_of_sq_le (by norm_num)
  have hge6 : 6 ≤ (s : ℝ) := calc (6 : ℝ) = c₁ * ((3 / c₁) * 2) := by field_simp; norm_num
    _ ≤ c₁ * (M * Real.sqrt 4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (le_max_right _ _) hsqrt4 (by norm_num) (by positivity)) hc₁.le
    _ ≤ (s : ℝ) := by simpa [t] using hs_ge
  have hs_le4 : (s : ℝ) ≤ 4 := by exact_mod_cast hs_le
  linarith

private lemma ceil_logb_three_halves_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1 : ℝ) ≤
      (2 / Real.log (3 / 2) + 1 / Real.log 2) * Real.log (n : ℝ) := by
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hceil : (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ : ℝ) < Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) hlog32_pos.le)
  have h2 : 2 ≤ 2 * (Real.log (n : ℝ) / Real.log 2) := by
    have : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge; linarith
  have hinv : 1 / Real.log 2 ≤ 1 / Real.log (3 / 2 : ℝ) :=
    one_div_le_one_div_of_le hlog32_pos (Real.log_le_log (by norm_num) (by norm_num))
  have hcoef : 1 / Real.log (3 / 2 : ℝ) + 2 / Real.log 2 ≤
      2 / Real.log (3 / 2 : ℝ) + 1 / Real.log 2 := by
    have : (2 / Real.log (3 / 2 : ℝ) + 1 / Real.log 2) -
        (1 / Real.log (3 / 2 : ℝ) + 2 / Real.log 2) =
        1 / Real.log (3 / 2 : ℝ) - 1 / Real.log 2 := by ring
    linarith
  calc (⌈Real.logb (3 / 2) (n : ℝ)⌉₊ + 1 : ℝ)
      ≤ Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) + 2 := by linarith
    _ ≤ Real.log (n : ℝ) / Real.log (3 / 2 : ℝ) + 2 * (Real.log (n : ℝ) / Real.log 2) := by
        linarith
    _ = (1 / Real.log (3 / 2 : ℝ) + 2 / Real.log 2) * Real.log (n : ℝ) := by ring
    _ ≤ (2 / Real.log (3 / 2 : ℝ) + 1 / Real.log 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg (by linarith))

private lemma exists_raw_strongProd_of_sep_bounds {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) {t : ℝ → ℝ}
    (ht_nonneg : ∀ ⦃x : ℝ⦄, 0 < x → 0 ≤ t x) (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ))
    {L η : ℝ} (hs_raw_lo : L ≤ (treePowerSepParam Δ (Fintype.card V) t : ℝ))
    (hs_raw_hi : (treePowerSepParam Δ (Fintype.card V) t : ℝ) ≤
      (treePowerStepParam Δ : ℝ) * η * 2 * L) :
    ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ 1 + 8 * Δ ∧
      (∀ u, T.degree u ≤ 1 + 8 * Δ) ∧ (∀ u, (T.neighborSet u).ncard ≤ 1 + 8 * Δ) ∧
      L ≤ (s : ℝ) ∧ (s : ℝ) ≤ treeProdConstFactor Δ η * L ∧
      (m : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  classical
  let s_raw := treePowerSepParam Δ (Fintype.card V) t
  let M_k := treeProdBlockWidth Δ; let s := M_k * s_raw
  obtain ⟨m, T, hdec, hm1, hm_le, hT_tree, hT_max, hT_deg, hT_nc, hG_emb⟩ :=
    exists_tree_strongProd_of_induce_treewidth_bound G hdeg ht_nonneg ht_mono htw
  have hMk_pos : 1 ≤ M_k := one_le_treeProdBlockWidth Δ
  have hs_raw_pos : 1 ≤ s_raw := one_le_treePowerSepParam Fintype.card_pos ht_nonneg
  have hs_pos : 1 ≤ s := Nat.mul_pos hMk_pos hs_raw_pos
  have hMk1_R : (1 : ℝ) ≤ (M_k : ℝ) := by exact_mod_cast hMk_pos
  have hs_eq_R : (s : ℝ) = (M_k : ℝ) * (s_raw : ℝ) := by push_cast [s]; rfl
  have hm_real : (m : ℝ) ≤ (M_k : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 := by
    have hnat : (m : ℝ) ≤ ((Fintype.card V / s_raw : ℕ) : ℝ) + 1 := by exact_mod_cast hm_le
    have hdiv_le : ((Fintype.card V / s_raw : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (s_raw : ℝ) :=
      Nat.cast_div_le
    have hMk_pos_R : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hMk_pos
    have hs_raw_pos_R : (0 : ℝ) < (s_raw : ℝ) := Nat.cast_pos.mpr hs_raw_pos
    have heq_div : (Fintype.card V : ℝ) / (s_raw : ℝ) =
        (M_k : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) := by rw [hs_eq_R]; field_simp
    linarith
  have hd_bnd := one_le_degree_bound_of_treePowerStepParam hΔ
  have hs_hi_bound : (s : ℝ) ≤ treeProdConstFactor Δ η * L := by
    rw [hs_eq_R]
    exact (mul_le_mul_of_nonneg_left hs_raw_hi (Nat.cast_nonneg M_k)).trans_eq
      (by dsimp [treeProdConstFactor]; ring)
  exact ⟨m, s, T, hdec, hm1, hs_pos, hT_tree, hT_max.trans hd_bnd,
    fun u ↦ (hT_deg u).trans hd_bnd, fun u ↦ (hT_nc u).trans hd_bnd, by nlinarith,
    hs_hi_bound, hm_real, by simpa only [s, M_k, treeProdBlockWidth, mul_assoc] using hG_emb⟩

private lemma clamp_strongProd_of_raw {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₁ c₂ L : ℝ} (hc₁_pos : 0 < c₁) (hc₁_le_one : c₁ ≤ 1)
    (hc₂_ge1 : 1 ≤ c₂) (hL_le_hi : L ≤ max 1 L) (hL_c1 : c₁ * max 1 L ≤ L)
    (hraw : ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ 1 + 8 * Δ ∧
      (∀ u, T.degree u ≤ 1 + 8 * Δ) ∧ (∀ u, (T.neighborSet u).ncard ≤ 1 + 8 * Δ) ∧
      L ≤ (s : ℝ) ∧ (s : ℝ) ≤ c₂ * L ∧
      (m : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)) :
    ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧ T.IsTree ∧ T.maxDegree ≤ 1 + 8 * Δ ∧
      (∀ u, T.degree u ≤ 1 + 8 * Δ) ∧ (∀ u, (T.neighborSet u).ncard ≤ 1 + 8 * Δ) ∧
      c₁ * min (Fintype.card V : ℝ) (max 1 L) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ c₂ * min (Fintype.card V : ℝ) (max 1 L) ∧
      (m : ℝ) ≤ ((treeProdBlockWidth Δ : ℝ) + 1) * ((Fintype.card V : ℝ) / (s : ℝ)) ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  obtain ⟨m_r, s_r, T_r, hdec_r, hm1, hs1, hTr_tree, hTr_max, hTr_deg, hTr_nc, hsr_lo, hsr_hi,
    hm_le_r, hG_emb_r⟩ := hraw
  let n := Fintype.card V; have hn_pos : 1 ≤ n := Fintype.card_pos
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  by_cases hs_gt : n < s_r
  · obtain ⟨m, _, T, hdec, hm1', rfl, hT_tree, hT_max, hT_deg, hT_nc, hm_le, hG_emb⟩ :=
      embed_product_trivial_single_bag G (1 + 8 * Δ) (by omega)
    have hn_lt_sr : (n : ℝ) < (s_r : ℝ) := by exact_mod_cast hs_gt
    have hn_le_c2 : (n : ℝ) ≤ c₂ * min (n : ℝ) (max 1 L) := by
      rcases le_total (n : ℝ) (max 1 L) with hle | hle
      · rw [min_eq_left hle]; exact le_mul_of_one_le_left hn_pos_R.le hc₂_ge1
      · rw [min_eq_right hle]
        exact (hn_lt_sr.le.trans hsr_hi).trans (mul_le_mul_of_nonneg_left hL_le_hi (by linarith))
    refine ⟨m, n, T, hdec, hm1', hn_pos, le_rfl, hT_tree, hT_max, hT_deg, hT_nc,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₁_pos.le).trans
        (mul_le_of_le_one_left hn_pos_R.le hc₁_le_one), hn_le_c2, ?_, hG_emb⟩
    rw [div_self hn_pos_R.ne', mul_one]
    exact hm_le.trans (by linarith [show (0 : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) by positivity])
  · push Not at hs_gt
    have hsr_le_c2 : (s_r : ℝ) ≤ c₂ * min (n : ℝ) (max 1 L) := by
      rcases le_total (n : ℝ) (max 1 L) with hle | hle
      · rw [min_eq_left hle]
        exact (by exact_mod_cast hs_gt : (s_r : ℝ) ≤ (n : ℝ)).trans
          (le_mul_of_one_le_left hn_pos_R.le hc₂_ge1)
      · rw [min_eq_right hle]; exact hsr_hi.trans (mul_le_mul_of_nonneg_left hL_le_hi (by linarith))
    have hm_bound : (m_r : ℝ) ≤ ((treeProdBlockWidth Δ : ℝ) + 1) * ((n : ℝ) / (s_r : ℝ)) := by
      have h1ns : (1 : ℝ) ≤ (n : ℝ) / (s_r : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hs1)).mpr (by exact_mod_cast hs_gt)
      nlinarith [hm_le_r]
    exact ⟨m_r, s_r, T_r, hdec_r, hm1, hs1, hs_gt, hTr_tree, hTr_max, hTr_deg, hTr_nc,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₁_pos.le).trans (hL_c1.trans hsr_lo),
      hsr_le_c2, hm_bound, hG_emb_r⟩

private lemma exists_raw_strongProd_of_treewidth_le {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {Δ t : ℕ} (hΔ : 1 ≤ Δ) (hn : 2 ≤ Fintype.card V) (ht : 1 ≤ t)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ) (htw : G.treewidth ≤ t) :
    let η := (2 / Real.log (3 / 2) + 1 / Real.log 2) + 1
    ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ 1 + 8 * Δ ∧
      (∀ u, T.degree u ≤ 1 + 8 * Δ) ∧ (∀ u, (T.neighborSet u).ncard ≤ 1 + 8 * Δ) ∧
      (t : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ treeProdConstFactor Δ η * ((t : ℝ) * Real.log (Fintype.card V : ℝ)) ∧
      (m : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  let k := treePowerStepParam Δ; let η := (2 / Real.log (3 / 2) + 1 / Real.log 2) + 1
  let s_raw := treePowerSepParam Δ (Fintype.card V) (fun _ ↦ (t : ℝ))
  have ht_fn_tw : ∀ U : Finset V, 1 ≤ #U →
      ((G.induce (U : Set V)).treewidth : ℝ) ≤ (fun _ ↦ (t : ℝ)) (#U : ℝ) := fun U _ ↦ by
    have hmin : (G.induce (U : Set V)).IsMinor G :=
      SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h
    dsimp only; exact_mod_cast hmin.treewidth_le.trans htw
  have hs_raw_eq : s_raw = k + k * ((⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1) * (t + 1)) := by
    dsimp [s_raw, k]; rw [treePowerSepParam_def]
    have hsum : ∑ _i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1), ((t : ℝ) + 1) =
        ((⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [hsum, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.floor_natCast]
  have heq_R : (s_raw : ℝ) = (k : ℝ) +
      (k : ℝ) * (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    rw [hs_raw_eq]; push_cast; ring
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hn_ge2)
  have hlog_le_step : Real.log (Fintype.card V : ℝ) ≤
      (k : ℝ) * (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_treePowerStepParam Δ
    have h3 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (x := (3 / 2 : ℝ)) (by norm_num)]
    have h4 : Real.log (Fintype.card V : ℝ) ≤ 2 * Real.logb (3 / 2) (Fintype.card V : ℝ) := by
      have hlog_nn : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg (by linarith)
      rw [Real.logb, mul_div_assoc', le_div_iff₀ hlog32_pos]
      calc Real.log (Fintype.card V : ℝ) * Real.log (3 / 2 : ℝ)
          ≤ Real.log (Fintype.card V : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left h3 hlog_nn
        _ ≤ _ := by linarith
    have := Nat.le_ceil (Real.logb (3 / 2) (Fintype.card V : ℝ)); nlinarith
  have hs_raw_lo : (t : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (s_raw : ℝ) := by
    have hprod : (t : ℝ) * Real.log (Fintype.card V : ℝ) ≤
        (k : ℝ) * (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      calc (t : ℝ) * Real.log (Fintype.card V : ℝ)
          ≤ ((t + 1 : ℕ) : ℝ) * ((k : ℝ) * (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ)) :=
            mul_le_mul (by push_cast; linarith) hlog_le_step (by positivity) (by positivity)
        _ = _ := by ring
    linarith [show (0 : ℝ) ≤ k by positivity]
  have hs_raw_hi : (s_raw : ℝ) ≤ (k : ℝ) * η * 2 * ((t : ℝ) * Real.log (Fintype.card V : ℝ)) := by
    have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h1 : (k : ℝ) * (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) * ((t + 1 : ℕ) : ℝ) ≤
        (k : ℝ) * ((2 / Real.log (3 / 2) + 1 / Real.log 2) * Real.log (Fintype.card V : ℝ)) *
          (2 * (t : ℝ)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (ceil_logb_three_halves_le_mul_log hn) (Nat.cast_nonneg k))
        (by push_cast; linarith) (by positivity) (by positivity)
    have h2 : (k : ℝ) ≤ (k : ℝ) * (2 * (t : ℝ) * Real.log (Fintype.card V : ℝ)) := by
      have : 1 ≤ 2 * (t : ℝ) * Real.log (Fintype.card V : ℝ) := by nlinarith
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    rw [heq_R]; dsimp [η]; linarith
  exact exists_raw_strongProd_of_sep_bounds G hΔ (fun _ _ ↦ Nat.cast_nonneg t)
    (fun _ _ _ _ ↦ le_rfl) hdeg ht_fn_tw hs_raw_lo hs_raw_hi

/-- **Unclamped Lemma 2.1(i)** (`main.tex:414`): for `1 ≤ Δ`, constants `d ≤ 1 + 8 * Δ`,
`0 < c₁ ≤ c₂`, and `0 < C_v` depending solely on `Δ` yield an embedding `G ⊑ T ⊠ K_s` with
`c₁ t log n ≤ s ≤ c₂ t log n` and `|V(T)| ≤ C_v (n / s) + 1` whenever `2 ≤ n` and `1 ≤ t`. -/
theorem exists_tree_strongProd_of_treewidth_le_unclamped (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (c₁ c₂ C_v : ℝ), 1 ≤ d ∧ d ≤ 1 + 8 * Δ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C_v ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ),
        2 ≤ Fintype.card V → 1 ≤ t → (∀ v : V, (G.neighborSet v).ncard ≤ Δ) → G.treewidth ≤ t →
        ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
          1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ d ∧ (∀ u, T.degree u ≤ d) ∧
          (∀ u, (T.neighborSet u).ncard ≤ d) ∧
          c₁ * (t : ℝ) * Real.log (Fintype.card V : ℝ) ≤ (s : ℝ) ∧
          (s : ℝ) ≤ c₂ * (t : ℝ) * Real.log (Fintype.card V : ℝ) ∧
          (m : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
          G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  let η := (2 / Real.log (3 / 2) + 1 / Real.log 2) + 1
  have hη : 1 ≤ η := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2); have := Real.log_pos one_lt_two
    dsimp [η]; linarith [show 0 ≤ 2 / Real.log (3 / 2) + 1 / Real.log 2 by positivity]
  have hc₂_ge2 : 2 ≤ treeProdConstFactor Δ η := two_le_treeProdConstFactor Δ hη
  refine ⟨1 + 8 * Δ, 1, treeProdConstFactor Δ η, (treeProdBlockWidth Δ : ℝ), by omega, le_rfl,
    one_pos, by linarith, Nat.cast_pos.mpr (one_le_treeProdBlockWidth Δ),
    fun G t hn ht hdeg htw ↦ ?_⟩
  simpa only [one_mul, mul_assoc] using exists_raw_strongProd_of_treewidth_le G hΔ hn ht hdeg htw

/-- **Sharp Repaired Lemma 2.1(i)** (`main.tex:414`): valid for ALL `1 ≤ n` and ALL `t : ℕ`
(including `t = 0`, `n = 1`, or `s_raw > n`), clamping `s` to `1 ≤ s ≤ n` with
`s = Θ_Δ(min n (max 1 (t log n)))` and `|V(T)| ≤ C_v (n / s)`. -/
theorem exists_tree_strongProd_of_treewidth_le (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (c₁ c₂ C_v : ℝ), 1 ≤ d ∧ d ≤ 1 + 8 * Δ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < C_v ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (t : ℕ),
        (∀ v : V, (G.neighborSet v).ncard ≤ Δ) → G.treewidth ≤ t →
        ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
          1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
          (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
          c₁ * min (Fintype.card V : ℝ) (max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ))) ≤
            (s : ℝ) ∧
          (s : ℝ) ≤
            c₂ * min (Fintype.card V : ℝ) (max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ))) ∧
          (m : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / (s : ℝ)) ∧
          G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  classical
  let η := (2 / Real.log (3 / 2) + 1 / Real.log 2) + 1
  have hη : 1 ≤ η := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2); have := Real.log_pos one_lt_two
    dsimp [η]; linarith [show 0 ≤ 2 / Real.log (3 / 2) + 1 / Real.log 2 by positivity]
  let c₂ := treeProdConstFactor Δ η
  have hc₂_ge2 : 2 ≤ c₂ := two_le_treeProdConstFactor Δ hη
  have hc₂_ge1 : 1 ≤ c₂ := by linarith
  let C_v := (treeProdBlockWidth Δ : ℝ) + 1
  refine ⟨1 + 8 * Δ, 1 / c₂, c₂, C_v, by omega, le_rfl, by positivity,
    (div_le_self zero_le_one hc₂_ge1).trans hc₂_ge1, by positivity, fun {V} _ _ G t hdeg htw ↦ ?_⟩
  let n := Fintype.card V; have hn_pos : 1 ≤ n := Fintype.card_pos
  by_cases h_n1 : n ≤ 1
  · obtain ⟨m, _, T, hdec, hm1, rfl, hT_tree, hT_max, hT_deg, hT_nc, hm_le, hG_emb⟩ :=
      embed_product_trivial_single_bag G (1 + 8 * Δ) (by omega)
    have hn_eq : (Fintype.card V : ℝ) = 1 := by exact_mod_cast Nat.le_antisymm h_n1 hn_pos
    have hmin_eq : min (Fintype.card V : ℝ) (max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ))) =
        1 := by rw [hn_eq, Real.log_one, mul_zero]; norm_num
    refine ⟨m, Fintype.card V, T, hdec, hm1, hn_pos, le_rfl, hT_tree, hT_max, hT_deg, hT_nc,
      by rw [hmin_eq, mul_one, hn_eq]; exact div_le_self zero_le_one hc₂_ge1,
      by rw [hmin_eq, mul_one, hn_eq]; exact hc₂_ge1, ?_, hG_emb⟩
    rw [hn_eq, div_one]
    exact hm_le.trans
      (by dsimp [C_v]; linarith [show (0 : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) by positivity])
  · push Not at h_n1; have hn2 : 2 ≤ Fintype.card V := h_n1
    by_cases ht0 : t = 0
    · subst ht0
      have hG_bot : G = ⊥ := G.treewidth_eq_zero_iff.mp (Nat.le_zero.mp htw)
      have hdeg_path : ∀ u : Fin n, (SimpleGraph.pathGraph n).degree u ≤ 2 := fun u ↦ by
        rw [← (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
          (SimpleGraph.pathGraph n).coe_neighborFinset]
        let prev := Finset.univ.filter (fun v : Fin n ↦ v.1 + 1 = u.1)
        let next := Finset.univ.filter (fun v : Fin n ↦ u.1 + 1 = v.1)
        have hsub : (SimpleGraph.pathGraph n).neighborSet u ⊆
            ((prev ∪ next : Finset (Fin n)) : Set (Fin n)) := fun v hv ↦ by
          simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj] at hv
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and, prev, next]; exact hv.symm
        have hprev : #prev ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)
        have hnext : #next ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)
        have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset] at hnc
        exact hnc.trans ((Finset.card_union_le prev next).trans (by omega))
      have hnc_path : ∀ u : Fin n, ((SimpleGraph.pathGraph n).neighborSet u).ncard ≤ 1 + 8 * Δ :=
        fun u ↦ by
          rw [← (SimpleGraph.pathGraph n).coe_neighborFinset u, Set.ncard_coe_finset,
            (SimpleGraph.pathGraph n).card_neighborFinset_eq_degree]
          exact (hdeg_path u).trans (by omega)
      have hG_emb : G ⊑ SimpleGraph.pathGraph n ⊠ SimpleGraph.completeGraph (Fin 1) := by
        let e := Fintype.equivFin V
        refine ⟨⟨⟨fun v ↦ (e v, 0), fun {u v} huv ↦ ?_⟩,
          fun u v h ↦ e.injective (Prod.ext_iff.mp h).1⟩⟩
        rw [hG_bot] at huv; exact False.elim huv
      have hmin_eq : min (Fintype.card V : ℝ)
          (max 1 (((0 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ))) = 1 := by
        norm_num; exact_mod_cast hn_pos
      have hs_lo_0 : (1 / c₂) * min (Fintype.card V : ℝ)
          (max 1 (((0 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ))) ≤ ((1 : ℕ) : ℝ) := by
        rw [hmin_eq, mul_one, Nat.cast_one]; exact div_le_self zero_le_one hc₂_ge1
      have hs_hi_0 : ((1 : ℕ) : ℝ) ≤ c₂ * min (Fintype.card V : ℝ)
          (max 1 (((0 : ℕ) : ℝ) * Real.log (Fintype.card V : ℝ))) := by
        rw [hmin_eq, mul_one, Nat.cast_one]; exact hc₂_ge1
      have hm_le_0 : (n : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / ((1 : ℕ) : ℝ)) := by
        rw [Nat.cast_one, div_one]; exact le_mul_of_one_le_left (Nat.cast_nonneg n)
          (by dsimp [C_v]; linarith [show (0 : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) by positivity])
      exact ⟨n, 1, SimpleGraph.pathGraph n, inferInstance, hn_pos, le_rfl, hn_pos,
        SimpleGraph.isTree_pathGraph.mpr (by omega),
        (SimpleGraph.pathGraph n).maxDegree_le_of_forall_degree_le _
          (fun u ↦ (hdeg_path u).trans (by omega)),
        fun u ↦ (hdeg_path u).trans (by omega), hnc_path, hs_lo_0, hs_hi_0, hm_le_0, hG_emb⟩
    · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
      have htlog_ge_half : (1 / 2 : ℝ) ≤ (t : ℝ) * Real.log (Fintype.card V : ℝ) := by
        have ht1_R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        calc (1 / 2 : ℝ) = 1 * (1 / 2) := by norm_num
          _ ≤ (t : ℝ) * Real.log (Fintype.card V : ℝ) :=
              mul_le_mul ht1_R hlog_ge_half (by norm_num) (by positivity)
      have hc1_c2 : (1 / c₂) * max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
          (t : ℝ) * Real.log (Fintype.card V : ℝ) := by
        have h1 : (1 / c₂ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hc₂_ge2
        have h2 : max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
            2 * ((t : ℝ) * Real.log (Fintype.card V : ℝ)) := max_le (by linarith) (by linarith)
        nlinarith [show 0 ≤ max 1 ((t : ℝ) * Real.log (Fintype.card V : ℝ)) by positivity]
      exact clamp_strongProd_of_raw G hΔ (by positivity) (div_le_self zero_le_one hc₂_ge1) hc₂_ge1
        (le_max_right _ _) hc1_c2 (exists_raw_strongProd_of_treewidth_le G hΔ hn2 ht1 hdeg htw)

private lemma exists_raw_strongProd_of_hereditary {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {Δ : ℕ} (hΔ : 1 ≤ Δ) (hn : 2 ≤ Fintype.card V)
    {t : ℝ → ℝ} {c_log α : ℝ} (hc_log : 0 < c_log) (ht_pos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < t x)
    (ht_mono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y)
    (ht_log : ∀ ⦃x : ℝ⦄, 2 ≤ x → c_log * Real.log x ≤ t x) (hα : 0 < α)
    (ht_scale : ∀ ⦃lam x : ℝ⦄, 0 < lam → lam ≤ 1 → 0 < x → t (lam * x) ≤ lam ^ α * t x)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ Δ)
    (htw : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ)) :
    let η := (1 / (1 - (2 / 3 : ℝ) ^ α) + 1) +
      (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2
    ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ 1 + 8 * Δ ∧
      (∀ u, T.degree u ≤ 1 + 8 * Δ) ∧ (∀ u, (T.neighborSet u).ncard ≤ 1 + 8 * Δ) ∧
      t (Fintype.card V : ℝ) ≤ (s : ℝ) ∧
      (s : ℝ) ≤ treeProdConstFactor Δ η * t (Fintype.card V : ℝ) ∧
      (m : ℝ) ≤ (treeProdBlockWidth Δ : ℝ) * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
      G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  let k := treePowerStepParam Δ; let r : ℝ := (2 / 3 : ℝ) ^ α
  let η := (1 / (1 - r) + 1) + (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2
  have hn_pos_R : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge2_R : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  let sum_val := ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
    (t ((2 / 3 : ℝ) ^ i * (Fintype.card V : ℝ)) + 1)
  have hsum_nonneg : 0 ≤ sum_val := Finset.sum_nonneg fun i _ ↦ by
    linarith [ht_pos (mul_pos (by positivity : (0 : ℝ) < (2 / 3) ^ i) hn_pos_R)]
  have hs_raw_lt : (k : ℝ) + (k : ℝ) * sum_val <
      (treePowerSepParam Δ (Fintype.card V) t : ℝ) + 1 := by
    rw [treePowerSepParam_def]; exact Nat.lt_floor_add_one _
  have hs_raw_le : (treePowerSepParam Δ (Fintype.card V) t : ℝ) ≤ (k : ℝ) + (k : ℝ) * sum_val := by
    rw [treePowerSepParam_def]; exact Nat.floor_le (by positivity)
  have hsum_ge_t0 : t (Fintype.card V : ℝ) + 1 ≤ sum_val := by
    simpa using Finset.single_le_sum
      (f := fun i ↦ t ((2 / 3 : ℝ) ^ i * (Fintype.card V : ℝ)) + 1)
      (fun i _ ↦ by linarith [ht_pos (mul_pos (by positivity : (0 : ℝ) < (2 / 3) ^ i) hn_pos_R)])
      (Finset.mem_range.mpr (Nat.succ_pos _) :
        0 ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1))
  have hs_raw_lo : t (Fintype.card V : ℝ) ≤ (treePowerSepParam Δ (Fintype.card V) t : ℝ) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_treePowerStepParam Δ
    have := (ht_pos hn_pos_R).le; nlinarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) α
  have hr_lt1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hgeom_le : ∀ N : ℕ, ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := fun N ↦ by
    rw [geom_sum_eq hr_lt1.ne]
    have : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
      have : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'; field_simp; ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) (by linarith)
  have hsum_t_ub : ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
      t ((2 / 3 : ℝ) ^ i * (Fintype.card V : ℝ)) ≤ (1 / (1 - r)) * t (Fintype.card V : ℝ) := by
    calc ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          t ((2 / 3 : ℝ) ^ i * (Fintype.card V : ℝ))
        ≤ ∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
            r ^ i * t (Fintype.card V : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hsc := ht_scale (by positivity : (0 : ℝ) < (2 / 3) ^ i)
            (pow_le_one₀ (by norm_num) (by norm_num)) hn_pos_R
          have : ((2 / 3 : ℝ) ^ i) ^ α = r ^ i := by
            rw [← Real.rpow_natCast (2 / 3 : ℝ) i, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rwa [this] at hsc
      _ = (∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1), r ^ i) *
            t (Fintype.card V : ℝ) := by rw [Finset.sum_mul]
      _ ≤ (1 / (1 - r)) * t (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right (hgeom_le _) (ht_pos hn_pos_R).le
  have hceil_le : (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) ≤
      (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * t (Fintype.card V : ℝ) := by
    have htl : Real.log (Fintype.card V : ℝ) ≤ t (Fintype.card V : ℝ) / c_log :=
      (le_div_iff₀ hc_log).mpr (by rw [mul_comm]; exact ht_log hn_ge2_R)
    have hpos_coef : 0 ≤ 2 / Real.log (3 / 2 : ℝ) + 1 / Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2); have := Real.log_pos one_lt_two
      positivity
    calc (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ)
        ≤ (2 / Real.log (3 / 2) + 1 / Real.log 2) * (t (Fintype.card V : ℝ) / c_log) :=
          (ceil_logb_three_halves_le_mul_log hn).trans (mul_le_mul_of_nonneg_left htl hpos_coef)
      _ = _ := by ring
  have hsum_ub : sum_val ≤ η * t (Fintype.card V : ℝ) := by
    have hsplit : sum_val =
        (∑ i ∈ Finset.range (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1),
          t ((2 / 3 : ℝ) ^ i * (Fintype.card V : ℝ))) +
          (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) := by
      dsimp [sum_val]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsplit]; have := (ht_pos hn_pos_R).le
    have h1 : (⌈Real.logb (3 / 2) (Fintype.card V : ℝ)⌉₊ + 1 : ℝ) ≤
        ((2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2) * t (Fintype.card V : ℝ) := by
      nlinarith [hceil_le]
    dsimp [η]; nlinarith [hsum_t_ub, h1]
  have hs_raw_hi : (treePowerSepParam Δ (Fintype.card V) t : ℝ) ≤
      (k : ℝ) * η * 2 * t (Fintype.card V : ℝ) := by
    have hk1 : (k : ℝ) ≤ (k : ℝ) * sum_val :=
      le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith [hsum_ge_t0, (ht_pos hn_pos_R).le])
    calc (treePowerSepParam Δ (Fintype.card V) t : ℝ) ≤ 2 * (k : ℝ) * sum_val := by linarith
      _ ≤ 2 * (k : ℝ) * (η * t (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ub (by positivity)
      _ = _ := by ring
  exact exists_raw_strongProd_of_sep_bounds G hΔ (fun _ hx ↦ (ht_pos hx).le) ht_mono hdeg htw
    hs_raw_lo hs_raw_hi

private lemma eta_hereditary_ge_one {c_log α : ℝ} (hc_log : 0 < c_log) (hα : 0 < α) :
    1 ≤ (1 / (1 - (2 / 3 : ℝ) ^ α) + 1) +
      (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2 := by
  have hr_lt1 : (2 / 3 : ℝ) ^ α < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hr_pos : 0 < (2 / 3 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2); have := Real.log_pos one_lt_two
  have h1 : 1 ≤ 1 / (1 - (2 / 3 : ℝ) ^ α) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 0 ≤ (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2 := by positivity
  linarith

/-- **Unclamped Lemma 2.1(ii)** (`main.tex:415`): for `1 ≤ Δ`, `α > 0`, `c_log > 0`, and any
hereditary graph class `P` whose `x`-vertex members have treewidth at most `t(x)` (with
`c_log * log x ≤ t(x)` for `2 ≤ x` and `t(λ x) ≤ λ^α t(x)` for `0 < λ ≤ 1`), constants `d ≤ 1 + 8Δ`
and `C_v > 0` depending solely on `Δ`, and `0 < c₁ ≤ c₂` depending on `(Δ, α, c_log)`, give an
embedding `G ⊑ T ⊠ K_s` with `c₁ t(n) ≤ s ≤ c₂ t(n)` and `|V(T)| ≤ C_v (n / s) + 1` for `n ≥ 2`. -/
theorem exists_tree_strongProd_of_hereditary_unclamped.{u} (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (C_v : ℝ), 1 ≤ d ∧ d ≤ 1 + 8 * Δ ∧ 0 < C_v ∧
      ∀ {c_log α : ℝ}, 0 < c_log → 0 < α →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ (P : ∀ {X : Type u}, SimpleGraph X → Prop) (t : ℝ → ℝ),
          (∀ ⦃X Y : Type u⦄ [Finite X] [Finite Y] {H : SimpleGraph X} {G : SimpleGraph Y},
            P G → (∃ f : H →g G, Function.Injective f) → P H) →
          (∀ ⦃x : ℝ⦄, 0 < x → 0 < t x) → (∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y) →
          (∀ ⦃x : ℝ⦄, 2 ≤ x → c_log * Real.log x ≤ t x) →
          (∀ ⦃lam x : ℝ⦄, 0 < lam → lam ≤ 1 → 0 < x → t (lam * x) ≤ lam ^ α * t x) →
          (∀ {X : Type u} [Finite X] (G : SimpleGraph X),
            P G → (G.treewidth : ℝ) ≤ t (Nat.card X)) →
          ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
            2 ≤ Fintype.card V → P G → (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
            ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
              1 ≤ m ∧ 1 ≤ s ∧ T.IsTree ∧ T.maxDegree ≤ d ∧ (∀ u, T.degree u ≤ d) ∧
              (∀ u, (T.neighborSet u).ncard ≤ d) ∧
              c₁ * t (Fintype.card V : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ c₂ * t (Fintype.card V : ℝ) ∧
              (m : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / (s : ℝ)) + 1 ∧
              G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  refine ⟨1 + 8 * Δ, (treeProdBlockWidth Δ : ℝ), by omega, le_rfl,
    Nat.cast_pos.mpr (one_le_treeProdBlockWidth Δ), fun {c_log α} hc_log hα ↦ ?_⟩
  let η := (1 / (1 - (2 / 3 : ℝ) ^ α) + 1) +
    (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2
  have := two_le_treeProdConstFactor Δ (eta_hereditary_ge_one hc_log hα)
  refine ⟨1, treeProdConstFactor Δ η, one_pos, by linarith,
    fun P t hP_her ht_pos ht_mono ht_log ht_scale hP_tw V _ _ G hn hPG hdeg ↦ ?_⟩
  have htw_U : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ) :=
    fun U _ ↦ by
      have hPU : P (G.induce (U : Set V)) :=
        hP_her hPG ⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩
      exact ((Set.ncard_def (U : Set V)).symm.trans (Set.ncard_coe_finset U)) ▸
        hP_tw (G.induce (U : Set V)) hPU
  simpa only [one_mul] using exists_raw_strongProd_of_hereditary G hΔ hn hc_log ht_pos ht_mono
    ht_log hα ht_scale hdeg htw_U

/-- **Sharp Repaired Lemma 2.1(ii)** (`main.tex:415`): valid for ALL `1 ≤ n` (including `n = 1` and
large `t(n)`), clamping `s` to `1 ≤ s ≤ n` with `s = Θ_{Δ,α,c_log}(min n (max 1 (t(n))))` and
`|V(T)| ≤ C_v (n / s)` where `d ≤ 1 + 8Δ` and `C_v` depend solely on `Δ`. -/
theorem exists_tree_strongProd_of_hereditary.{u} (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (C_v : ℝ), 1 ≤ d ∧ d ≤ 1 + 8 * Δ ∧ 0 < C_v ∧
      ∀ {c_log α : ℝ}, 0 < c_log → 0 < α →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ (P : ∀ {X : Type u}, SimpleGraph X → Prop) (t : ℝ → ℝ),
          (∀ ⦃X Y : Type u⦄ [Finite X] [Finite Y] {H : SimpleGraph X} {G : SimpleGraph Y},
            P G → (∃ f : H →g G, Function.Injective f) → P H) →
          (∀ ⦃x : ℝ⦄, 0 < x → 0 < t x) → (∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y) →
          (∀ ⦃x : ℝ⦄, 2 ≤ x → c_log * Real.log x ≤ t x) →
          (∀ ⦃lam x : ℝ⦄, 0 < lam → lam ≤ 1 → 0 < x → t (lam * x) ≤ lam ^ α * t x) →
          (∀ {X : Type u} [Finite X] (G : SimpleGraph X),
            P G → (G.treewidth : ℝ) ≤ t (Nat.card X)) →
          ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
            P G → (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
            ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
              1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
              (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
              c₁ * min (Fintype.card V : ℝ) (max 1 (t (Fintype.card V : ℝ))) ≤ (s : ℝ) ∧
              (s : ℝ) ≤ c₂ * min (Fintype.card V : ℝ) (max 1 (t (Fintype.card V : ℝ))) ∧
              (m : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / (s : ℝ)) ∧
              G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  let C_v := (treeProdBlockWidth Δ : ℝ) + 1
  refine ⟨1 + 8 * Δ, C_v, by omega, le_rfl, by positivity, fun {c_log α} hc_log hα ↦ ?_⟩
  let η := (1 / (1 - (2 / 3 : ℝ) ^ α) + 1) +
    (2 / Real.log (3 / 2) + 1 / Real.log 2) / c_log * 2
  let c₂ := treeProdConstFactor Δ η
  have hc₂_ge2 : 2 ≤ c₂ := two_le_treeProdConstFactor Δ (eta_hereditary_ge_one hc_log hα)
  have hc₂_ge1 : 1 ≤ c₂ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₁ := min (1 / c₂) (min (c_log * Real.log 2) 1)
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (lt_min (mul_pos hc_log hlog2_pos) one_pos)
  have hc₁_le_one : c₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_one.trans hc₂_ge1,
    fun P t hP_her ht_pos ht_mono ht_log ht_scale hP_tw V _ _ G hPG hdeg ↦ ?_⟩
  let n := Fintype.card V; have hn_pos : 1 ≤ n := Fintype.card_pos
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  by_cases h_n1 : n ≤ 1
  · obtain ⟨m, _, T, hdec, hm1, rfl, hT_tree, hT_max, hT_deg, hT_nc, hm_le, hG_emb⟩ :=
      embed_product_trivial_single_bag G (1 + 8 * Δ) (by omega)
    have hn_eq : (Fintype.card V : ℝ) = 1 := by exact_mod_cast Nat.le_antisymm h_n1 hn_pos
    have hmin_eq : min (Fintype.card V : ℝ) (max 1 (t (Fintype.card V : ℝ))) = 1 := by
      rw [hn_eq]; exact min_eq_left (le_max_left 1 _)
    refine ⟨m, Fintype.card V, T, hdec, hm1, hn_pos, le_rfl, hT_tree, hT_max, hT_deg, hT_nc,
      by rw [hmin_eq, mul_one, hn_eq]; exact hc₁_le_one,
      by rw [hmin_eq, mul_one, hn_eq]; exact hc₂_ge1, ?_, hG_emb⟩
    rw [hn_eq, div_one]
    exact hm_le.trans (by dsimp [C_v]; linarith [show (0 : ℝ) ≤ treeProdBlockWidth Δ by positivity])
  · push Not at h_n1; have hn2 : 2 ≤ Fintype.card V := h_n1
    have htw_U : ∀ U : Finset V, 1 ≤ #U → ((G.induce (U : Set V)).treewidth : ℝ) ≤ t (#U : ℝ) :=
      fun U _ ↦ by
        have hPU : P (G.induce (U : Set V)) :=
          hP_her hPG ⟨⟨Subtype.val, fun h ↦ h⟩, Subtype.val_injective⟩
        exact ((Set.ncard_def (U : Set V)).symm.trans (Set.ncard_coe_finset U)) ▸
          hP_tw (G.induce (U : Set V)) hPU
    have htn_ge_clog : c_log * Real.log 2 ≤ t (Fintype.card V : ℝ) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
        hc_log.le).trans (ht_log (by exact_mod_cast hn2))
    have htn_ge_prod : c₁ * max 1 (t (Fintype.card V : ℝ)) ≤ t (Fintype.card V : ℝ) := by
      have hc1_le_min : c₁ ≤ min (c_log * Real.log 2) 1 := min_le_right _ _
      rcases le_total 1 (t (Fintype.card V : ℝ)) with hle | hle
      · rw [max_eq_right hle]
        exact mul_le_of_le_one_left (ht_pos hn_pos_R).le (hc1_le_min.trans (min_le_right _ _))
      · rw [max_eq_left hle, mul_one]
        exact hc1_le_min.trans ((min_le_left _ _).trans htn_ge_clog)
    exact clamp_strongProd_of_raw G hΔ hc₁_pos hc₁_le_one hc₂_ge1 (le_max_right _ _) htn_ge_prod
      (exists_raw_strongProd_of_hereditary G hΔ hn2 hc_log ht_pos ht_mono ht_log hα ht_scale hdeg
        htw_U)

/-- Direct `main.tex:415` specialization of `exists_tree_strongProd_of_hereditary` accepting
`∀ x > 0, c_log * log x ≤ t x` and `∀ lam x > 0, t(lam x) ≤ lam^α t x`. -/
theorem exists_tree_strongProd_of_hereditary_all_pos.{u} (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (C_v : ℝ), 1 ≤ d ∧ d ≤ 1 + 8 * Δ ∧ 0 < C_v ∧
      ∀ {c_log α : ℝ}, 0 < c_log → 0 < α →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        ∀ (P : ∀ {X : Type u}, SimpleGraph X → Prop) (t : ℝ → ℝ),
          (∀ ⦃X Y : Type u⦄ [Finite X] [Finite Y] {H : SimpleGraph X} {G : SimpleGraph Y},
            P G → (∃ f : H →g G, Function.Injective f) → P H) →
          (∀ ⦃x : ℝ⦄, 0 < x → 0 < t x) → (∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → t x ≤ t y) →
          (∀ ⦃x : ℝ⦄, 0 < x → c_log * Real.log x ≤ t x) →
          (∀ ⦃lam x : ℝ⦄, 0 < lam → 0 < x → t (lam * x) ≤ lam ^ α * t x) →
          (∀ {X : Type u} [Finite X] (G : SimpleGraph X),
            P G → (G.treewidth : ℝ) ≤ t (Nat.card X)) →
          ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
            P G → (∀ v : V, (G.neighborSet v).ncard ≤ Δ) →
            ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
              1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card V ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
              (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
              c₁ * min (Fintype.card V : ℝ) (max 1 (t (Fintype.card V : ℝ))) ≤ (s : ℝ) ∧
              (s : ℝ) ≤ c₂ * min (Fintype.card V : ℝ) (max 1 (t (Fintype.card V : ℝ))) ∧
              (m : ℝ) ≤ C_v * ((Fintype.card V : ℝ) / (s : ℝ)) ∧
              G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  obtain ⟨d, C_v, hd1, hd_le, hCv_pos, hmain⟩ := exists_tree_strongProd_of_hereditary.{u} Δ hΔ
  exact ⟨d, C_v, hd1, hd_le, hCv_pos, fun {c_log α} hc_log hα ↦ by
    obtain ⟨c₁, c₂, hc₁, hc12, hbody⟩ := hmain hc_log hα
    exact ⟨c₁, c₂, hc₁, hc12, fun P t hP_her ht_pos ht_mono ht_log ht_scale hP_tw V _ _ G hPG
      hdeg ↦ hbody P t hP_her ht_pos ht_mono (fun x hx ↦ ht_log (by linarith))
        (fun lam x hl _ hx ↦ ht_scale hl hx) hP_tw G hPG hdeg⟩⟩

/-! ### 5. Corollary 2.2: proper minor-closed and planar classes -/

/-- **Corollary 2.2 (`\label{cor:planarandminorclosed}`, `main.tex:425–430`)**: every bounded-degree
graph `G` in a proper minor-closed class `P` embeds into `T ⊠ K_s` where `s ≤ c √n`,
`|V(T)| ≤ c √n`, and `Δ(T) ≤ d`, derived directly from Lemma 2.1(ii) with `t(x) = C √x` and
`α = 1 / 2`. -/
theorem exists_tree_strongProd_of_isMinorClosedPred.{u} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : SimpleGraph.IsMinorClosedPred P)
    (hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀) :
    ∃ (d : ℕ) (c : ℝ), 1 ≤ d ∧ 0 < c ∧
      ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X),
        P G → (∀ v : X, (G.neighborSet v).ncard ≤ Δ) →
        ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
          1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card X ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
          (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
          (s : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          (m : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  obtain ⟨C, hC_pos, hC_tw⟩ :=
    SimpleGraph.exists_treewidth_le_mul_sqrt_of_isMinorClosedPred hP hproper
  obtain ⟨d, C_v, hd1, _, hCv_pos, hlem⟩ := exists_tree_strongProd_of_hereditary.{u} Δ hΔ
  obtain ⟨c₁, c₂, hc₁_pos, hc12, hbody⟩ := hlem (c_log := C / 2) (α := 1 / 2) (by positivity)
    (by norm_num)
  let t : ℝ → ℝ := fun x ↦ C * Real.sqrt x
  let c : ℝ := max (c₂ * max 1 C) (C_v / (c₁ * min 1 C))
  have hc_pos : 0 < c := lt_of_lt_of_le
    (mul_pos (lt_of_lt_of_le hc₁_pos hc12) (lt_of_lt_of_le one_pos (le_max_left 1 C)))
    (le_max_left _ _)
  refine ⟨d, c, hd1, hc_pos, fun {X} _ _ G hPG hdeg ↦ ?_⟩
  obtain ⟨m, s, T, hdec, hm1, hs1, hs_le, hT_tree, hT_max, hT_deg, hT_nc, hs_lo, hs_hi, hm_le,
    hG_emb⟩ := hbody P t
      (fun _ _ _ _ H G hG ⟨f, hf⟩ ↦ (SimpleGraph.isMinorClosedPred_iff.mp hP) hG
        (SimpleGraph.IsMinor.of_injective_of_adj hf fun _ _ h ↦ f.map_adj h))
      (fun _ hx ↦ mul_pos hC_pos (Real.sqrt_pos.mpr hx))
      (fun _ _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hC_pos.le)
      (fun x hx ↦ (mul_le_mul_of_nonneg_left (log_le_two_sqrt (by linarith))
        (by positivity)).trans_eq (by dsimp [t]; ring))
      (fun lam x hlam _ _ ↦ by
        dsimp only [t]; rw [Real.sqrt_mul hlam.le, Real.sqrt_eq_rpow]; exact le_of_eq (by ring))
      hC_tw G hPG hdeg
  have hn_pos_R : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (Fintype.card X : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (Fintype.card_pos (α := X)))
  have hsqrt_le_n : Real.sqrt (Fintype.card X : ℝ) ≤ (Fintype.card X : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
    have hsq : Real.sqrt (Fintype.card X : ℝ) ≤ Real.sqrt ((Fintype.card X : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hn_pos_R.le] at hsq
  have hmax_ub : max 1 (t (Fintype.card X : ℝ)) ≤ max 1 C * Real.sqrt (Fintype.card X : ℝ) :=
    max_le ((one_mul 1).symm.trans_le
        (mul_le_mul (le_max_left _ _) h1_le_sqrt zero_le_one (by positivity)))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hmin_lb : min 1 C * Real.sqrt (Fintype.card X : ℝ) ≤
      min (Fintype.card X : ℝ) (max 1 (t (Fintype.card X : ℝ))) :=
    le_min ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_left _ _)).trans hsqrt_le_n)
      ((mul_le_mul_of_nonneg_right (min_le_right 1 C) (Real.sqrt_nonneg _)).trans
        (le_max_right _ _))
  have hs_ub : (s : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) :=
    calc (s : ℝ) ≤ c₂ * min (Fintype.card X : ℝ) (max 1 (t (Fintype.card X : ℝ))) := hs_hi
      _ ≤ c₂ * (max 1 C * Real.sqrt (Fintype.card X : ℝ)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hmax_ub) (by linarith [hc₁_pos, hc12])
      _ = (c₂ * max 1 C) * Real.sqrt (Fintype.card X : ℝ) := by ring
      _ ≤ c * Real.sqrt (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hs_lb : c₁ * min 1 C * Real.sqrt (Fintype.card X : ℝ) ≤ (s : ℝ) :=
    calc c₁ * min 1 C * Real.sqrt (Fintype.card X : ℝ)
        = c₁ * (min 1 C * Real.sqrt (Fintype.card X : ℝ)) := by ring
      _ ≤ c₁ * min (Fintype.card X : ℝ) (max 1 (t (Fintype.card X : ℝ))) :=
          mul_le_mul_of_nonneg_left hmin_lb hc₁_pos.le
      _ ≤ (s : ℝ) := hs_lo
  have hm_ub : (m : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) := by
    have hns_le : (Fintype.card X : ℝ) / (s : ℝ) ≤
        Real.sqrt (Fintype.card X : ℝ) / (c₁ * min 1 C) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hs1) (mul_pos hc₁_pos (lt_min one_pos hC_pos))]
      calc (Fintype.card X : ℝ) * (c₁ * min 1 C)
          = (Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ)) * (c₁ * min 1 C) :=
            by rw [Real.mul_self_sqrt hn_pos_R.le]
        _ = Real.sqrt (Fintype.card X : ℝ) * (c₁ * min 1 C * Real.sqrt (Fintype.card X : ℝ)) := by
            ring
        _ ≤ Real.sqrt (Fintype.card X : ℝ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_left hs_lb (Real.sqrt_nonneg _)
    calc (m : ℝ) ≤ C_v * ((Fintype.card X : ℝ) / (s : ℝ)) := hm_le
      _ ≤ C_v * (Real.sqrt (Fintype.card X : ℝ) / (c₁ * min 1 C)) :=
          mul_le_mul_of_nonneg_left hns_le hCv_pos.le
      _ = (C_v / (c₁ * min 1 C)) * Real.sqrt (Fintype.card X : ℝ) := by ring
      _ ≤ c * Real.sqrt (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  exact ⟨m, s, T, hdec, hm1, hs1, hs_le, hT_tree, hT_max, hT_deg, hT_nc, hs_ub, hm_ub, hG_emb⟩

/-- `maxDegree ≤ Δ` wrapper for `exists_tree_strongProd_of_isMinorClosedPred`. -/
theorem exists_tree_strongProd_of_isMinorClosedPred_maxDegree.{u} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {P : ∀ {X : Type u}, SimpleGraph X → Prop} (hP : SimpleGraph.IsMinorClosedPred P)
    (hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀) :
    ∃ (d : ℕ) (c : ℝ), 1 ≤ d ∧ 0 < c ∧
      ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj],
        P G → G.maxDegree ≤ Δ →
        ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
          1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card X ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
          (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
          (s : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          (m : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  obtain ⟨d, c, hd1, hc_pos, hbody⟩ := exists_tree_strongProd_of_isMinorClosedPred hΔ hP hproper
  exact ⟨d, c, hd1, hc_pos, fun {X} _ _ G _ hPG hdeg ↦ hbody G hPG fun v ↦ by
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree v).trans hdeg⟩

/-- **Corollary 2.2 for planar graphs**: every bounded-degree
Wagner-planar graph embeds as a subgraph into `T ⊠ K_s` with `s, |V(T)| ≤ c √n` and `Δ(T) ≤ d`. -/
theorem exists_tree_strongProd_of_isWagnerPlanar.{u} {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ (d : ℕ) (c : ℝ), 1 ≤ d ∧ 0 < c ∧
      ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X),
        G.IsWagnerPlanar → (∀ v : X, (G.neighborSet v).ncard ≤ Δ) →
        ∃ (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
          1 ≤ m ∧ 1 ≤ s ∧ s ≤ Fintype.card X ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
          (∀ u, T.degree u ≤ d) ∧ (∀ u, (T.neighborSet u).ncard ≤ d) ∧
          (s : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          (m : ℝ) ≤ c * Real.sqrt (Fintype.card X : ℝ) ∧
          G ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  let P : ∀ {X : Type u}, SimpleGraph X → Prop :=
    fun G ↦ ¬ (SimpleGraph.completeGraph (Fin 5)).IsMinor G
  have hP : SimpleGraph.IsMinorClosedPred P :=
    SimpleGraph.isMinorClosedPred_not_isMinor (SimpleGraph.completeGraph (Fin 5))
  have hproper : ∃ (Y : Type u) (_ : Finite Y) (H₀ : SimpleGraph Y), ¬ P H₀ := by
    refine ⟨ULift.{u} (Fin 5), inferInstance, SimpleGraph.completeGraph (ULift.{u} (Fin 5)), ?_⟩
    dsimp [P]; push Not
    exact SimpleGraph.IsMinor.of_injective_of_adj ULift.up_injective fun _ _ h ↦
      ULift.up_injective.ne h
  obtain ⟨d, c, hd1, hc_pos, hbody⟩ := exists_tree_strongProd_of_isMinorClosedPred.{u} hΔ hP hproper
  exact ⟨d, c, hd1, hc_pos, fun G hW hdeg ↦ hbody G hW.not_isMinor_completeGraph_fin5 hdeg⟩

/-- Concrete non-vacuity check on `SimpleGraph.cycleGraph 4`. -/
theorem exists_tree_strongProd_cycleGraph_four :
    ∃ (d : ℕ) (c : ℝ) (m s : ℕ) (T : SimpleGraph (Fin m)) (_ : DecidableRel T.Adj),
      1 ≤ d ∧ 0 < c ∧ 1 ≤ m ∧ 1 ≤ s ∧ s ≤ 4 ∧ T.IsTree ∧ T.maxDegree ≤ d ∧
      (s : ℝ) ≤ c * Real.sqrt 4 ∧ (m : ℝ) ≤ c * Real.sqrt 4 ∧
      SimpleGraph.cycleGraph 4 ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) := by
  obtain ⟨d, c, hd1, hc_pos, hbody⟩ := exists_tree_strongProd_of_isWagnerPlanar.{0} (Δ := 2)
    (by omega)
  obtain ⟨m, s, T, hdec, hm1, hs1, hs4, hT_tree, hT_max, _, _, hs_ub, hm_ub, hG_emb⟩ :=
    hbody (SimpleGraph.cycleGraph 4) (SimpleGraph.isWagnerPlanar_of_card_le_four _ (by simp))
      (cycleGraph_ncard_neighborSet_le_two (by omega))
  exact ⟨d, c, m, s, T, hdec, hd1, hc_pos, hm1, hs1, by simpa using hs4, hT_tree, hT_max,
    by simpa using hs_ub, by simpa using hm_ub, hG_emb⟩

end Papers.arxiv_2307_12028
