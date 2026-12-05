/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Wang, Xinmin Hou, Yue Ma, "Spectral
   extrema of graphs with bounded clique number and matching number", arXiv:2302.04695v1,
   https://arxiv.org/abs/2302.04695v1, DOI: https://doi.org/10.1016/j.laa.2023.03.026. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04695.Preliminaries
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Alon–Frankl Theorem on Bounded Clique and Matching Numbers

This module formalizes the Alon–Frankl Turán theorem for `{K_{k+1}, M_{s+1}}`-free graphs
(Theorem 1.1 / `\label{AF}` of Wang, Hou, and Ma, arXiv:2302.04695), purely under standard Lean
axioms:
- `card_edgeFinset_extremalGraph`: exact edge count
  `|(extremalGraph k n s).edgeFinset| = turanNumber s (k - 1) + s * (n - s)` for `2 ≤ k`, `s ≤ n`;
- `turanNumber_two_mul_add_one_le_exCliqueMatching`: lower bound
  `turanNumber (2 * s + 1) k ≤ exCliqueMatching n k s` for `1 ≤ k`, `2 * s + 1 ≤ n`;
- `turan_bound_le_max`: the pure arithmetic Turán–Alon–Frankl inequality;
- `alon_frankl_ex`:
  `exCliqueMatching n k s = max (turanNumber (2 * s + 1) k) (extremalGraph k n s).edgeFinset.card`
  for `2 ≤ k` and `2 * s + 1 ≤ n`.
-/

public section

namespace Papers.arxiv_2302_04695

open SimpleGraph
open scoped Matrix

section ExtremalLowerBounds

private lemma card_edgeFinset_congr {V : Type*} (G : SimpleGraph V) (f₁ f₂ : Fintype G.edgeSet) :
    @Finset.card _ (@SimpleGraph.edgeFinset V G f₁) =
      @Finset.card _ (@SimpleGraph.edgeFinset V G f₂) := by
  rw [Subsingleton.elim f₁ f₂]

/-- Exact edge count of `extremalGraph k n s`:
`|E(G_k(n, s))| = turanNumber s (k - 1) + s * (n - s)` for `2 ≤ k` and `s ≤ n`. -/
theorem card_edgeFinset_extremalGraph {k n s : ℕ} (_hk : 2 ≤ k) (hsn : s ≤ n) :
    (extremalGraph k n s).edgeFinset.card = turanNumber s (k - 1) + s * (n - s) := by
  let f₁ : Fin s → Fin n := Fin.castLE hsn
  let f₂ : Fin s × Fin (n - s) → Sym2 (Fin n) := fun p ↦ s(f₁ p.1, ⟨s + p.2.val, by omega⟩)
  let E₁ : Finset (Sym2 (Fin n)) := (turanGraph s (k - 1)).edgeFinset.image (Sym2.map f₁)
  let E₂ : Finset (Sym2 (Fin n)) := Finset.univ.image f₂
  have hE : (extremalGraph k n s).edgeFinset = E₁ ∪ E₂ := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, extremalGraph_adj, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, E₁, E₂]
    constructor
    · rintro (⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩)
      · refine Or.inl ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ?_, by simp [Sym2.map_mk, f₁]⟩
        simpa [mem_edgeSet, turanGraph_adj] using hne
      · refine Or.inr ⟨(⟨u.val, hu⟩, ⟨v.val - s, by omega⟩), ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by dsimp only; omega)⟩)
      · refine Or.inr ⟨(⟨v.val, hv⟩, ⟨u.val - s, by omega⟩), ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext (by dsimp only; omega)⟩)
    · rintro (⟨e₀, he₀, heq⟩ | ⟨⟨a, b⟩, heq⟩)
      · induction e₀ using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, turanGraph_adj] at he₀
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨a.isLt, b.isLt, he₀⟩
        · exact Or.inl ⟨b.isLt, a.isLt, he₀.symm⟩
      · simp only [f₂, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨a.isLt, by simp⟩)
        · exact Or.inr (Or.inr ⟨by simp, a.isLt⟩)
  have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨⟨a, b⟩, -, heq⟩ := Finset.mem_image.mp he2
    induction e₀ using Sym2.ind with | _ x y =>
    simp only [f₂, f₁, Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff, Fin.val_castLE] at heq
    rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact absurd y.isLt (by omega);
      exact absurd x.isLt (by omega)]
  have hf₂_inj : Function.Injective f₂ := fun p₁ p₂ heq ↦ by
    simp only [f₂, f₁, Sym2.eq_iff, Fin.ext_iff, Fin.val_castLE] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · ext <;> [exact h1; omega]
    · exact absurd p₁.1.isLt (by omega)
  rw [hE, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castLE_injective hsn)),
    Finset.card_image_of_injective _ hf₂_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private def turanEmbedded (n k m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val < m ∧ v.val < m ∧ u.val % k ≠ v.val % k
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ ↦ hne rfl⟩

private lemma turanEmbedded_adj {n k m : ℕ} {u v : Fin n} :
    (turanEmbedded n k m).Adj u v ↔ u.val < m ∧ v.val < m ∧ u.val % k ≠ v.val % k :=
  Iff.rfl

private instance instDecidableRelTuranEmbeddedAdj (n k m : ℕ) :
    DecidableRel (turanEmbedded n k m).Adj :=
  fun _ _ ↦ decidable_of_iff _ turanEmbedded_adj.symm

private lemma turanEmbedded_cliqueFree {n k m : ℕ} (hk : 1 ≤ k) :
    (turanEmbedded n k m).CliqueFree (k + 1) := by
  have hcol : (turanEmbedded n k m).Colorable k :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % k, Nat.mod_lt _ hk⟩) fun {u v} huv hEq ↦ by
      rw [turanEmbedded_adj] at huv; simp only [Fin.mk.injEq] at hEq; exact huv.2.2 hEq⟩
  exact hcol.cliqueFree (Nat.lt_succ_self k)

private lemma turanEmbedded_isMatchingFree {n k s : ℕ} :
    IsMatchingFree (turanEmbedded n k (2 * s + 1)) (s + 1) := by
  rw [isMatchingFree_succ_iff_maxMatchingSize_le, SimpleGraph.maxMatchingSize_le_iff]
  intro M hM; classical
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < 2 * s + 1)
  have hScard : S.card ≤ 2 * s + 1 := by
    have hsub : S.image Fin.val ⊆ Finset.range (2 * s + 1) := fun x hx ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    exact le_trans (Finset.card_le_card hsub) (Finset.card_range _).le
  have hsub_verts : edgeMatchingVerts M ⊆ S := fun v hv ↦ by
    rw [mem_edgeMatchingVerts_iff] at hv; obtain ⟨e, heM, hve⟩ := hv
    have hedge : e ∈ (turanEmbedded n k (2 * s + 1)).edgeSet := hM.1 heM
    induction e using Sym2.ind with | _ x y =>
    have hadj : (turanEmbedded n k (2 * s + 1)).Adj x y := hedge
    rw [turanEmbedded_adj] at hadj
    rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
      [exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.1⟩;
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.2.1⟩]
  have hcard : 2 * M.card ≤ 2 * s + 1 := by
    rw [← hM.card_edgeMatchingVerts]; exact le_trans (Finset.card_le_card hsub_verts) hScard
  omega

private lemma card_edgeFinset_turanEmbedded {n k m : ℕ} (hm : m ≤ n) :
    (turanEmbedded n k m).edgeFinset.card = turanNumber m k := by
  have himg : ((turanGraph m k).edgeFinset.image (Sym2.map (Fin.castLE hm))) =
      (turanEmbedded n k m).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [Finset.mem_image, mem_edgeFinset, mem_edgeSet, turanEmbedded_adj]
    constructor
    · rintro ⟨e₀, he₀, heq⟩; induction e₀ using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, turanGraph_adj] at he₀; simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a.isLt, b.isLt, he₀⟩
      · exact ⟨b.isLt, a.isLt, he₀.symm⟩
    · rintro ⟨hu, hv, hne⟩
      refine ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), ?_, by simp [Sym2.map_mk, Fin.castLE]⟩
      simpa [mem_edgeSet, turanGraph_adj] using hne
  rw [← himg, Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castLE_injective hm))]

/-- Lower bound for `exCliqueMatching`: embedding `T_k(2s + 1)` into `n` vertices shows
`turanNumber (2 * s + 1) k ≤ exCliqueMatching n k s`. -/
theorem turanNumber_two_mul_add_one_le_exCliqueMatching {n k s : ℕ} (hk : 1 ≤ k)
    (hn : 2 * s + 1 ≤ n) :
    turanNumber (2 * s + 1) k ≤ exCliqueMatching n k s := by
  rw [← card_edgeFinset_turanEmbedded (k := k) hn]
  refine card_edgeFinset_le_exCliqueMatching (turanEmbedded n k (2 * s + 1)) ?_
  rw [isForbiddenFree_iff]
  exact ⟨turanEmbedded_cliqueFree hk, turanEmbedded_isMatchingFree⟩

end ExtremalLowerBounds

section PureTuranArithmetic

private lemma turanNumber_le_turanNumber_succ (m r : ℕ) :
    turanNumber m r ≤ turanNumber (m + 1) r := by
  have hsub : (turanGraph m r).edgeFinset.image (Sym2.map Fin.castSucc) ⊆
      (turanGraph (m + 1) r).edgeFinset := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset] at he₀ ⊢; simpa [turanGraph_adj] using he₀
  rw [show turanNumber m r = ((turanGraph m r).edgeFinset.image (Sym2.map Fin.castSucc)).card from
    (Finset.card_image_of_injective _
      (Sym2.map.injective (Fin.castSucc_injective (n := m)))).symm]
  exact Finset.card_le_card hsub

private lemma turanNumber_add_mul_sub_mono {k n s x y : ℕ} (hxy : x ≤ y) (hys : y ≤ s)
    (hn : 2 * s + 1 ≤ n) :
    turanNumber x (k - 1) + x * (n - x) ≤ turanNumber y (k - 1) + y * (n - y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep1 := ih (by omega) (by omega)
    have ht := turanNumber_le_turanNumber_succ (x + d) (k - 1)
    have hm : (x + d) * (n - (x + d)) ≤ (x + d + 1) * (n - (x + d + 1)) := by
      zify [show x + d ≤ n by omega, show x + d + 1 ≤ n by omega]
      have h2 : 2 * ((x : ℤ) + (d : ℤ)) + 1 ≤ (n : ℤ) := by
        exact_mod_cast (by omega : 2 * (x + d) + 1 ≤ n)
      nlinarith
    exact le_trans hstep1 (add_le_add ht hm)

private lemma turanNumber_eq_choose_two_of_le {m r : ℕ} (hmr : m ≤ r) :
    turanNumber m r = m.choose 2 := by
  have htop : turanGraph m r = ⊤ := turanGraph_eq_top.mpr (Or.inr hmr)
  change (turanGraph m r).edgeFinset.card = m.choose 2
  have hcard : (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m.choose 2 := by
    simpa [Fintype.card_fin] using (card_edgeFinset_top_eq_card_choose_two (V := Fin m))
  rw [← hcard]; congr 1; ext e; simp [mem_edgeFinset, htop]

private lemma two_mul_turanNumber_eq_of_le {m r : ℕ} (hmr : m ≤ r) :
    2 * (turanNumber m r : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  rw [turanNumber_eq_choose_two_of_le hmr]
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  have h2z : (2 : ℤ) * (m.choose 2 : ℤ) = (m * (m - 1) : ℕ) := by exact_mod_cast h2
  rw [h2z]; rcases m with _ | m <;> [simp; (push_cast; ring)]

private lemma eight_mul_turanNumber_bounds {m r : ℕ} (hr : 0 < r) :
    4 * ((r : ℤ) - 1) * (m : ℤ) ^ 2 - (r : ℤ) ^ 2 ≤ 8 * (r : ℤ) * (turanNumber m r : ℤ) ∧
      8 * (r : ℤ) * (turanNumber m r : ℤ) ≤ 4 * ((r : ℤ) - 1) * (m : ℤ) ^ 2 := by
  let t : ℕ := m % r; let q : ℕ := m / r
  have hm_eq : m = r * q + t := (Nat.div_add_mod m r).symm
  have ht_lt : t < r := Nat.mod_lt m hr; have ht_le : t ≤ m := Nat.mod_le m r
  obtain ⟨d, hd⟩ := (Nat.even_mul_pred_self r).two_dvd
  have hsq : m ^ 2 - t ^ 2 = r * q * (r * q + 2 * t) :=
    Nat.sub_eq_of_eq_add (by rw [hm_eq]; ring)
  have hdvd : (m ^ 2 - t ^ 2) * (r - 1) = (2 * r) * (d * q ^ 2 + q * t * (r - 1)) := by
    rw [hsq]
    calc r * q * (r * q + 2 * t) * (r - 1) = r * (r * (r - 1) * q ^ 2 + 2 * q * t * (r - 1)) := by
          ring
      _ = r * (2 * d * q ^ 2 + 2 * q * t * (r - 1)) := by rw [hd]
      _ = (2 * r) * (d * q ^ 2 + q * t * (r - 1)) := by ring
  have hdiv_eq : 2 * r * ((m ^ 2 - t ^ 2) * (r - 1) / (2 * r)) = (m ^ 2 - t ^ 2) * (r - 1) := by
    rw [hdvd, Nat.mul_div_cancel_left _ (by omega)]
  have hchoose : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
  have h2r : 2 * r * turanNumber m r = (m ^ 2 - t ^ 2) * (r - 1) + r * (t * (t - 1)) := by
    rw [turanNumber_eq, mul_add]
    change 2 * r * ((m ^ 2 - t ^ 2) * (r - 1) / (2 * r)) + 2 * r * t.choose 2 = _
    rw [hdiv_eq, show 2 * r * t.choose 2 = r * (2 * t.choose 2) by ring, hchoose]
  have h2r_z : 2 * (r : ℤ) * (turanNumber m r : ℤ) =
      ((m : ℤ) ^ 2 - (t : ℤ) ^ 2) * ((r : ℤ) - 1) + (r : ℤ) * ((t : ℤ) * ((t : ℤ) - 1)) := by
    have hcast : ((2 * r * turanNumber m r : ℕ) : ℤ) =
        (((m ^ 2 - t ^ 2) * (r - 1) + r * (t * (t - 1)) : ℕ) : ℤ) := congrArg Nat.cast h2r
    have htt : ((t * (t - 1) : ℕ) : ℤ) = (t : ℤ) * ((t : ℤ) - 1) := by
      rcases t with _ | t' <;> [simp; (push_cast; ring)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_sub (Nat.pow_le_pow_left ht_le 2), Nat.cast_sub hr, htt] at hcast
    exact hcast
  have h8r_z : 8 * (r : ℤ) * (turanNumber m r : ℤ) =
      4 * ((r : ℤ) - 1) * (m : ℤ) ^ 2 - 4 * (t : ℤ) * ((r : ℤ) - (t : ℤ)) := by linarith [h2r_z]
  have hlo : 4 * (t : ℤ) * ((r : ℤ) - (t : ℤ)) ≤ (r : ℤ) ^ 2 := by
    linarith [sq_nonneg ((r : ℤ) - 2 * (t : ℤ))]
  have hhi : 0 ≤ 4 * (t : ℤ) * ((r : ℤ) - (t : ℤ)) := by
    have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
    have htr : (t : ℤ) ≤ r := by exact_mod_cast ht_lt.le
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma turan_rem_ineq (b c s k : ℤ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hbc : b + c = s)
    (hk : 3 ≤ k) (hks : k ≤ 2 * s) :
    b * (k + 4) * (k - 1) ^ 2 + c * (k - 1) * k ^ 2 ≤
      4 * b * c * s * (3 * k ^ 2 - 8 * k + 4) := by
  by_cases hk3 : k = 3
  · subst hk3; let b₁ : ℤ := b - 1; let c₁ : ℤ := c - 1
    have hb₁ : 0 ≤ b₁ := sub_nonneg.mpr hb; have hc₁ : 0 ≤ c₁ := sub_nonneg.mpr hc
    have hdiff : 4 * b * c * s * (3 * (3 : ℤ) ^ 2 - 8 * 3 + 4) -
          (b * (3 + 4) * (3 - 1) ^ 2 + c * (3 - 1) * 3 ^ 2) =
        10 + 56 * b₁ + 66 * c₁ + 112 * b₁ * c₁ + 28 * b₁ ^ 2 + 28 * c₁ ^ 2 +
          28 * b₁ ^ 2 * c₁ + 28 * b₁ * c₁ ^ 2 := by dsimp only [b₁, c₁]; rw [← hbc]; ring
    have hnn : 0 ≤ 10 + 56 * b₁ + 66 * c₁ + 112 * b₁ * c₁ + 28 * b₁ ^ 2 + 28 * c₁ ^ 2 +
        28 * b₁ ^ 2 * c₁ + 28 * b₁ * c₁ ^ 2 := by positivity
    linarith
  · let m : ℤ := k - 4; have hm : 0 ≤ m := by omega
    have h3k : 0 ≤ 3 * k ^ 2 - 8 * k + 4 := by
      linarith [show 0 ≤ 3 * m ^ 2 + 16 * m + 20 by positivity,
        show 3 * k ^ 2 - 8 * k + 4 = 3 * m ^ 2 + 16 * m + 20 by dsimp only [m]; ring]
    have hpoly1 : (k + 4) * (k - 1) ^ 2 ≤ k * (3 * k ^ 2 - 8 * k + 4) := by
      linarith [show 0 ≤ 2 * m ^ 3 + 14 * m ^ 2 + 27 * m + 8 by positivity,
        show k * (3 * k ^ 2 - 8 * k + 4) - (k + 4) * (k - 1) ^ 2 =
          2 * m ^ 3 + 14 * m ^ 2 + 27 * m + 8 by dsimp only [m]; ring]
    have hpoly2 : (k - 1) * k ^ 2 ≤ k * (3 * k ^ 2 - 8 * k + 4) := by
      linarith [show 0 ≤ (m + 4) * (2 * m ^ 2 + 9 * m + 8) by positivity,
        show k * (3 * k ^ 2 - 8 * k + 4) - (k - 1) * k ^ 2 =
          (m + 4) * (2 * m ^ 2 + 9 * m + 8) by dsimp only [m]; ring]
    have hk2cs : k ≤ 2 * c * s := by nlinarith
    have hk2bs : k ≤ 2 * b * s := by nlinarith
    have hterm1 : b * (k + 4) * (k - 1) ^ 2 ≤ 2 * b * c * s * (3 * k ^ 2 - 8 * k + 4) := by
      have h1 := mul_le_mul_of_nonneg_left hpoly1 (by linarith : 0 ≤ b)
      have h2 : (b * k) * (3 * k ^ 2 - 8 * k + 4) ≤
          (b * (2 * c * s)) * (3 * k ^ 2 - 8 * k + 4) := by gcongr
      linarith
    have hterm2 : c * (k - 1) * k ^ 2 ≤ 2 * b * c * s * (3 * k ^ 2 - 8 * k + 4) := by
      have h1 := mul_le_mul_of_nonneg_left hpoly2 (by linarith : 0 ≤ c)
      have h2 : (c * k) * (3 * k ^ 2 - 8 * k + 4) ≤
          (c * (2 * b * s)) * (3 * k ^ 2 - 8 * k + 4) := by gcongr
      linarith
    linarith

/-- Pure natural-number Turán–Alon–Frankl inequality comparing `(b, 2c + 1)` against the two
extremal bounds `|E(T_k(2s + 1))|` and `|E(G_k(n, s))|`. -/
theorem turan_bound_le_max {n k s b c : ℕ} (hk : 2 ≤ k) (hc : 1 ≤ c) (hbc : b + c = s)
    (hn : 2 * s + 1 ≤ n) :
    turanNumber b (k - 1) + b * (n - b) + turanNumber (2 * c + 1) k ≤
      max (turanNumber (2 * s + 1) k) (turanNumber s (k - 1) + s * (n - s)) := by
  by_cases hb0 : b = 0
  · subst hb0; have hcs : c = s := by omega
    subst hcs; have ht0 : turanNumber 0 (k - 1) = 0 := by
      rw [turanNumber_eq_choose_two_of_le (Nat.zero_le _)]; norm_num
    rw [ht0, zero_mul, zero_add, zero_add]; exact le_max_left _ _
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  by_cases hk2 : k = 2
  · subst hk2
    have ht1 : ∀ m, turanNumber m (2 - 1) = 0 := fun m ↦ by
      change (turanGraph m 1).edgeFinset.card = 0; simp [turanGraph_one]
    have ht2 : turanNumber (2 * c + 1) 2 = c ^ 2 + c := by
      rw [turanNumber_two, show (2 * c + 1) ^ 2 = 4 * (c ^ 2 + c) + 1 by ring]; omega
    rw [ht1 b, ht1 s, ht2, zero_add, zero_add]; refine le_trans ?_ (le_max_right _ _)
    zify [show b ≤ n by omega, show s ≤ n by omega]
    have hs_z : (b : ℤ) + (c : ℤ) = (s : ℤ) := by exact_mod_cast hbc
    have hn_z : 2 * (s : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
    have hc_z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    nlinarith
  have hk3 : 3 ≤ k := by omega
  let L₁ : ℕ := turanNumber (2 * s + 1) k; let L₂ : ℕ := turanNumber s (k - 1) + s * (n - s)
  let F : ℕ := turanNumber b (k - 1) + b * (n - b) + turanNumber (2 * c + 1) k
  suffices hcomb : 0 ≤ (c : ℤ) * ((L₁ : ℤ) - (F : ℤ)) + (b : ℤ) * ((L₂ : ℤ) - (F : ℤ)) by
    by_contra hnot; simp only [le_max_iff, not_or, not_le] at hnot
    have h1 : (L₁ : ℤ) < (F : ℤ) := by exact_mod_cast hnot.1
    have h2 : (L₂ : ℤ) < (F : ℤ) := by exact_mod_cast hnot.2
    have hb_z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    have hc_z : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    nlinarith
  have hbc_z : (b : ℤ) + (c : ℤ) = (s : ℤ) := by exact_mod_cast hbc
  have hcancel : (c : ℤ) * ((L₁ : ℤ) - (F : ℤ)) + (b : ℤ) * ((L₂ : ℤ) - (F : ℤ)) =
      (c : ℤ) * (L₁ : ℤ) + (b : ℤ) * (turanNumber s (k - 1) : ℤ) -
        (s : ℤ) * (turanNumber b (k - 1) : ℤ) -
        (s : ℤ) * (turanNumber (2 * c + 1) k : ℤ) - (b : ℤ) * (c : ℤ) * (s : ℤ) := by
    have hnb : ((n - b : ℕ) : ℤ) = (n : ℤ) - (b : ℤ) := Nat.cast_sub (by omega)
    have hns : ((n - s : ℕ) : ℤ) = (n : ℤ) - (s : ℤ) := Nat.cast_sub (by omega)
    dsimp only [L₁, L₂, F]; push_cast; rw [hnb, hns, ← hbc_z]; ring
  rw [hcancel]
  by_cases hsk : 2 * s + 1 ≤ k
  · have hL1 : 2 * (L₁ : ℤ) = (2 * (s : ℤ) + 1) * (2 * (s : ℤ)) := by
      have h := two_mul_turanNumber_eq_of_le hsk; push_cast at h; linarith
    have hts := two_mul_turanNumber_eq_of_le (show s ≤ k - 1 by omega)
    have htb := two_mul_turanNumber_eq_of_le (show b ≤ k - 1 by omega)
    have htc : 2 * (turanNumber (2 * c + 1) k : ℤ) = (2 * (c : ℤ) + 1) * (2 * (c : ℤ)) := by
      have h := two_mul_turanNumber_eq_of_le (show 2 * c + 1 ≤ k by omega)
      push_cast at h; linarith
    have h_id : (c : ℤ) * (2 * (L₁ : ℤ)) + (b : ℤ) * (2 * (turanNumber s (k - 1) : ℤ)) -
        (s : ℤ) * (2 * (turanNumber b (k - 1) : ℤ)) -
        (s : ℤ) * (2 * (turanNumber (2 * c + 1) k : ℤ)) - 2 * (b : ℤ) * (c : ℤ) * (s : ℤ) =
        3 * (b : ℤ) * (c : ℤ) * (s : ℤ) := by rw [hL1, hts, htb, htc, ← hbc_z]; ring
    have hpos : 0 ≤ 3 * (b : ℤ) * (c : ℤ) * (s : ℤ) := by positivity
    linarith
  · have hks : k ≤ 2 * s := by omega
    have hb1_L1 := (eight_mul_turanNumber_bounds (m := 2 * s + 1) (r := k) (by omega)).1
    have hb1_ts := (eight_mul_turanNumber_bounds (m := s) (r := k - 1) (by omega)).1
    have hb2_tb := (eight_mul_turanNumber_bounds (m := b) (r := k - 1) (by omega)).2
    have hb2_tc := (eight_mul_turanNumber_bounds (m := 2 * c + 1) (r := k) (by omega)).2
    have hk1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Nat.cast_sub (by omega)
    rw [hk1_z] at hb1_ts hb2_tb
    have hk3_z : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
    have hmul_L1 := mul_le_mul_of_nonneg_left hb1_L1
      (mul_nonneg (Int.natCast_nonneg c) (by linarith : (0 : ℤ) ≤ (k : ℤ) - 1))
    have hmul_ts := mul_le_mul_of_nonneg_left hb1_ts
      (mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg k))
    have hmul_tb := mul_le_mul_of_nonneg_left hb2_tb
      (mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg k))
    have hmul_tc := mul_le_mul_of_nonneg_left hb2_tc
      (mul_nonneg (Int.natCast_nonneg s) (by linarith : (0 : ℤ) ≤ (k : ℤ) - 1))
    have hid : (c : ℤ) * ((k : ℤ) - 1) * (4 * ((k : ℤ) - 1) * ((2 * s + 1 : ℕ) : ℤ) ^ 2 -
          (k : ℤ) ^ 2) +
        (b : ℤ) * (k : ℤ) * (4 * ((k : ℤ) - 1 - 1) * (s : ℤ) ^ 2 - ((k : ℤ) - 1) ^ 2) -
        (s : ℤ) * (k : ℤ) * (4 * ((k : ℤ) - 1 - 1) * (b : ℤ) ^ 2) -
        (s : ℤ) * ((k : ℤ) - 1) * (4 * ((k : ℤ) - 1) * ((2 * c + 1 : ℕ) : ℤ) ^ 2) -
        8 * (k : ℤ) * ((k : ℤ) - 1) * (b : ℤ) * (c : ℤ) * (s : ℤ) =
        4 * (b : ℤ) * (c : ℤ) * (s : ℤ) * (3 * (k : ℤ) ^ 2 - 8 * (k : ℤ) + 4) -
          (b : ℤ) * ((k : ℤ) + 4) * ((k : ℤ) - 1) ^ 2 -
          (c : ℤ) * ((k : ℤ) - 1) * (k : ℤ) ^ 2 := by push_cast; rw [← hbc_z]; ring
    have hrem := turan_rem_ineq b c s k (by exact_mod_cast hb1) (by exact_mod_cast hc) hbc_z hk3_z
      (by exact_mod_cast hks)
    have h8k_nonneg : 0 ≤ 8 * (k : ℤ) * ((k : ℤ) - 1) *
        ((c : ℤ) * (L₁ : ℤ) + (b : ℤ) * (turanNumber s (k - 1) : ℤ) -
          (s : ℤ) * (turanNumber b (k - 1) : ℤ) -
          (s : ℤ) * (turanNumber (2 * c + 1) k : ℤ) - (b : ℤ) * (c : ℤ) * (s : ℤ)) := by
      rw [show 8 * (k : ℤ) * ((k : ℤ) - 1) *
          ((c : ℤ) * (L₁ : ℤ) + (b : ℤ) * (turanNumber s (k - 1) : ℤ) -
            (s : ℤ) * (turanNumber b (k - 1) : ℤ) -
            (s : ℤ) * (turanNumber (2 * c + 1) k : ℤ) - (b : ℤ) * (c : ℤ) * (s : ℤ)) =
          (c : ℤ) * ((k : ℤ) - 1) * (8 * (k : ℤ) * (L₁ : ℤ)) +
            (b : ℤ) * (k : ℤ) * (8 * ((k : ℤ) - 1) * (turanNumber s (k - 1) : ℤ)) -
            (s : ℤ) * (k : ℤ) * (8 * ((k : ℤ) - 1) * (turanNumber b (k - 1) : ℤ)) -
            (s : ℤ) * ((k : ℤ) - 1) * (8 * (k : ℤ) * (turanNumber (2 * c + 1) k : ℤ)) -
            8 * (k : ℤ) * ((k : ℤ) - 1) * (b : ℤ) * (c : ℤ) * (s : ℤ) by ring]
      linarith [hmul_L1, hmul_ts, hmul_tb, hmul_tc, hid, hrem]
    exact nonneg_of_mul_nonneg_right h8k_nonneg (by nlinarith)

end PureTuranArithmetic

section SwitchingAndStructure

private lemma dotProduct_adjMatrix_ones {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun _ : V ↦ (1 : ℝ))) =
      2 * (G.edgeFinset.card : ℝ) := by
  simp only [dotProduct, one_mul, adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul,
    mul_one, card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma card_edgeFinset_sub_of_setSwitch {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S T : Finset V}
    (hSind : G.IsIndepSet (S : Set V))
    (hSu : ∀ u ∈ S, G.neighborFinset u = setNeighbor G S)
    (hSTno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    2 * ((setSwitch G S T).edgeFinset.card : ℝ) - 2 * (G.edgeFinset.card : ℝ) =
      2 * (S.card : ℝ) * (((setNeighbor G T).card : ℝ) - ((setNeighbor G S).card : ℝ)) := by
  have hq := dotProduct_adjMatrix_setSwitch_sub_mulVec hSind hSu hSTno (fun _ : V ↦ (1 : ℝ))
  rw [Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_adjMatrix_ones, dotProduct_adjMatrix_ones] at hq
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hq

private lemma card_edgeFinset_sub_of_setSwitch_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v₁ : V}
    (hno : ∀ u ∈ S, ¬ G.Adj v₁ u) :
    2 * ((setSwitch G S {v₁}).edgeFinset.card : ℝ) - 2 * (G.edgeFinset.card : ℝ) =
      2 * (∑ u ∈ S, ((G.degree v₁ : ℝ) - (G.degree u : ℝ))) +
        ∑ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ) := by
  have hq := dotProduct_adjMatrix_setSwitch_singleton_sub_mulVec hno (fun _ : V ↦ (1 : ℝ))
  rw [Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_adjMatrix_ones, dotProduct_adjMatrix_ones] at hq
  simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_neighborFinset_eq_degree] using hq

private lemma exists_exCliqueMatching_eq {n k s : ℕ} (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin n), IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.edgeFinset.card = exCliqueMatching n k s) := by
  classical
  let F : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ IsForbiddenFree G k s
  have hFne : F.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isForbiddenFree_bot hk⟩⟩
  let f : SimpleGraph (Fin n) → ℕ := fun G ↦ let := Classical.decRel G.Adj; G.edgeFinset.card
  obtain ⟨G, hGF, hGmax⟩ := Finset.exists_max_image F f hFne
  have hGfree : IsForbiddenFree G k s := (Finset.mem_filter.mp hGF).2
  refine ⟨G, hGfree, le_antisymm ?_ ?_⟩
  · let := Classical.decRel G.Adj; exact card_edgeFinset_le_exCliqueMatching G hGfree
  · refine exCliqueMatching_le fun H _ hH ↦ ?_
    rw [card_edgeFinset_congr H _ _]
    exact hGmax H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩)

private def isoCount {V : Type*} (m : ℕ) (A : Fin m → Finset V) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ (A i).card = 1).card

private def classCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) : ℕ :=
  (B.image fun v ↦ G.neighborFinset v).card

private lemma classCount_congr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) (B : Finset V) :
    @classCount V _ _ G d₁ B = @classCount V _ _ G d₂ B := by
  rw [Subsingleton.elim d₁ d₂]

private lemma isoCount_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {B : Finset V}
    {m : ℕ} {A : Fin m → Finset V} (hP : OddComponentPartition G B A) :
    isoCount m A ≤ Fintype.card V := by
  have hm_le : m ≤ Fintype.card V := calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i : Fin m, (A i).card := Finset.sum_le_sum fun i _ ↦ hP.card_pos i
    _ ≤ B.card + ∑ i : Fin m, (A i).card := Nat.le_add_left _ _
    _ = Fintype.card V := hP.card_add_sum_card
  exact le_trans (Finset.card_filter_le _ _) (by simpa using hm_le)

private lemma classCount_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) : classCount G B ≤ Fintype.card V :=
  le_trans Finset.card_image_le (Finset.card_le_univ B)

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hxy : x = y := Subtype.ext (by
    have hx := x.2; have hy := y.2
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact hx.trans hy.symm)
  subst hxy; exact Reachable.refl x

private lemma cliqueFree_setSwitch_singleton {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hcf : G.CliqueFree (k + 1))
    (S : Finset V) (v₁ : V) : (setSwitch G S {v₁}).CliqueFree (k + 1) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine cliqueFree_setSwitch_of_uniform_neighbor hcf ⟨v₁, Finset.mem_singleton_self v₁⟩ ?_ ?_
  · intro x hx y hy hne
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact (hne (hx.trans hy.symm)).elim
  · intro v hv; rw [Finset.mem_singleton.mp hv, setNeighbor_singleton]

private lemma exists_adj_of_connected_two_le {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hconn : (G.induce (S : Set V)).Connected) (hcard : 2 ≤ S.card)
    {v : V} (hv : v ∈ S) : ∃ z ∈ S, G.Adj v z := by
  classical
  obtain ⟨w, hw, hne⟩ : ∃ w ∈ S, w ≠ v := Finset.exists_mem_ne (by omega) v
  obtain ⟨p⟩ := hconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj _ => exact ⟨z.1, z.2, hadj⟩

private lemma switch_classes_step {n k s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : IsForbiddenFree G k s) {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)}
    (hP : OddComponentPartition G B A) (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s)
    {u₀ w₀ : Fin n} (hu₀ : u₀ ∈ B) (hw₀ : w₀ ∈ B)
    (hne : G.neighborFinset u₀ ≠ G.neighborFinset w₀) (hnoadj : ¬ G.Adj u₀ w₀)
    (hdeg : G.degree u₀ ≤ G.degree w₀) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      IsForbiddenFree G' k s ∧ OddComponentPartition G' B A ∧
        G.edgeFinset.card ≤ G'.edgeFinset.card ∧ classCount G' B < classCount G B := by
  let U := B.filter (fun u ↦ G.neighborFinset u = G.neighborFinset u₀)
  let W := B.filter (fun w ↦ G.neighborFinset w = G.neighborFinset w₀)
  let G' := setSwitch G U W
  have hclass_ind : ∀ c₀ : Fin n, G.IsIndepSet
      ((B.filter fun x ↦ G.neighborFinset x = G.neighborFinset c₀) : Set (Fin n)) :=
    fun c₀ x hx y hy _ hadj ↦ by
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hmem : y ∈ G.neighborFinset x := by rw [mem_neighborFinset]; exact hadj
      rw [hx', ← hy', mem_neighborFinset] at hmem; exact G.loopless.irrefl y hmem
  have hclass_unif : ∀ c₀ : Fin n,
      ∀ x ∈ B.filter fun u ↦ G.neighborFinset u = G.neighborFinset c₀,
      G.neighborFinset x =
        setNeighbor G (B.filter fun u ↦ G.neighborFinset u = G.neighborFinset c₀) :=
    fun c₀ x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).2; ext z
      simp only [mem_setNeighbor, mem_neighborFinset]
      refine ⟨fun hxz ↦ ⟨x, hx, hxz⟩, ?_⟩
      rintro ⟨y, hy, hyz⟩
      have hy' := (Finset.mem_filter.mp hy).2
      rw [← mem_neighborFinset, hy', ← hx', mem_neighborFinset] at hyz; exact hyz
  have hU_ind := hclass_ind u₀; have hW_ind := hclass_ind w₀
  have hU_unif := hclass_unif u₀; have hW_unif := hclass_unif w₀
  have hu₀U : u₀ ∈ U := Finset.mem_filter.mpr ⟨hu₀, rfl⟩
  have hw₀W : w₀ ∈ W := Finset.mem_filter.mpr ⟨hw₀, rfl⟩
  have hUW_no : ∀ u ∈ U, ∀ w ∈ W, ¬ G.Adj u w := fun u hu w hw hadj ↦ by
    have hu' := (Finset.mem_filter.mp hu).2; have hw' := (Finset.mem_filter.mp hw).2
    have h1 : w ∈ G.neighborFinset u₀ := by rw [← hu', mem_neighborFinset]; exact hadj
    rw [mem_neighborFinset] at h1
    have h2 : u₀ ∈ G.neighborFinset w₀ := by rw [← hw', mem_neighborFinset]; exact h1.symm
    rw [mem_neighborFinset] at h2; exact hnoadj h2.symm
  have hcf' : G'.CliqueFree (k + 1) := cliqueFree_setSwitch_of_uniform_neighbor
    (isForbiddenFree_iff.mp hG).1 ⟨w₀, hw₀W⟩ hW_ind hW_unif
  have hP' : OddComponentPartition G' B A := by
    have hnotU : ∀ i, ∀ v ∈ A i, v ∉ U := fun i v hv hvu ↦
      Finset.disjoint_left.mp (hP.disjoint_B i) (Finset.mem_filter.mp hvu).1 hv
    refine ⟨hP.disjoint_B, hP.pairwise_disjoint, hP.cover, ?_, ?_, hP.odd_card⟩
    · intro i
      rw [show G'.induce (A i : Set (Fin n)) = G.induce (A i : Set (Fin n)) by
        ext ⟨x, hx⟩ ⟨y, hy⟩
        simp only [comap_adj, Function.Embedding.coe_subtype, G', setSwitch_adj,
          hnotU i x hx, hnotU i y hy, and_self, ↓reduceIte]]
      exact hP.connected i
    · intro i j hij u hu v hv
      simp only [G', setSwitch_adj, hnotU i u hu, hnotU j v hv, and_self, ↓reduceIte]
      exact hP.no_cross_adj hij hu hv
  have hfree' : IsForbiddenFree G' k s :=
    isForbiddenFree_iff.mpr ⟨hcf', isMatchingFree_succ_of_oddComponentPartition hP' hsum⟩
  have hedge : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    have hsub := card_edgeFinset_sub_of_setSwitch hU_ind hU_unif hUW_no
    rw [(hU_unif u₀ hu₀U).symm, (hW_unif w₀ hw₀W).symm,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hsub
    have hU_nn : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hdeg_r : (G.degree u₀ : ℝ) ≤ (G.degree w₀ : ℝ) := by exact_mod_cast hdeg
    have hnn : (0 : ℝ) ≤ 2 * (G'.edgeFinset.card : ℝ) - 2 * (G.edgeFinset.card : ℝ) := by
      rw [hsub]; nlinarith
    exact_mod_cast (by linarith : (G.edgeFinset.card : ℝ) ≤ (G'.edgeFinset.card : ℝ))
  have hclass : classCount G' B < classCount G B := by
    classical
    let φ : Finset (Fin n) → Finset (Fin n) := fun S ↦ (S \ U) ∪ (if w₀ ∈ S then U else ∅)
    have hφ_eq : ∀ x ∈ B \ U, G'.neighborFinset x = φ (G.neighborFinset x) := fun x hx ↦ by
      have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2; ext y
      simp only [mem_neighborFinset, G', setSwitch_adj, hxU, false_and, ↓reduceIte,
        Finset.mem_union, Finset.mem_sdiff, φ]
      by_cases hyU : y ∈ U
      · simp only [hyU, ↓reduceIte, not_true_eq_false, and_false, false_or]
        refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hxW : G.Adj w₀ x := by
            rw [← mem_neighborFinset, ← (Finset.mem_filter.mp hw).2, mem_neighborFinset]
            exact hwy
          simp only [hxW.symm, ↓reduceIte, hyU]
        · split_ifs at h with hw0x
          · exact ⟨w₀, hw₀W, hw0x.symm⟩
          · exact (Finset.notMem_empty _ h).elim
      · simp only [hyU, ↓reduceIte, not_false_eq_true, and_true]
        refine ⟨Or.inl, fun h ↦ ?_⟩
        rcases h with h | h
        · exact h
        · split_ifs at h <;> [exact (hyU h).elim; exact (Finset.notMem_empty _ h).elim]
    have hw0_notU : w₀ ∉ U := fun h ↦ hne ((Finset.mem_filter.mp h).2.symm)
    have hU_eq : ∀ x ∈ U, G'.neighborFinset x = G'.neighborFinset w₀ := fun x hxU ↦ by
      ext y
      simp only [mem_neighborFinset, G', setSwitch_adj, hxU, hw0_notU, false_and, ↓reduceIte]
      by_cases hyU : y ∈ U
      · simp only [hyU, and_self, ↓reduceIte, false_iff]
        rintro ⟨w, hw, hww₀⟩
        have hm : w₀ ∈ G.neighborFinset w₀ := by
          rw [← (Finset.mem_filter.mp hw).2, mem_neighborFinset]; exact hww₀
        rw [mem_neighborFinset] at hm; exact G.loopless.irrefl w₀ hm
      · simp only [hyU, and_false, ↓reduceIte]
        refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun h ↦ ⟨w₀, hw₀W, h⟩⟩
        rw [← mem_neighborFinset, (Finset.mem_filter.mp hw).2, mem_neighborFinset] at hwy
        exact hwy
    have himg_sub : B.image (fun v ↦ G'.neighborFinset v) ⊆
        ((B \ U).image (fun v ↦ G.neighborFinset v)).image φ := fun S hS ↦ by
      obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hS
      by_cases hxU : x ∈ U
      · have hm : w₀ ∈ B \ U := Finset.mem_sdiff.mpr ⟨hw₀, hw0_notU⟩
        rw [hU_eq x hxU, hφ_eq w₀ hm]
        exact Finset.mem_image_of_mem φ (Finset.mem_image_of_mem _ hm)
      · have hm : x ∈ B \ U := Finset.mem_sdiff.mpr ⟨hxB, hxU⟩
        rw [hφ_eq x hm]
        exact Finset.mem_image_of_mem φ (Finset.mem_image_of_mem _ hm)
    have hnotmem : G.neighborFinset u₀ ∉ (B \ U).image (fun v ↦ G.neighborFinset v) := by
      intro hmem; obtain ⟨x, hxBU, hxeq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_sdiff] at hxBU; exact hxBU.2 (Finset.mem_filter.mpr ⟨hxBU.1, hxeq⟩)
    exact lt_of_le_of_lt ((Finset.card_le_card himg_sub).trans Finset.card_image_le)
      (Finset.card_lt_card ⟨Finset.image_subset_image Finset.sdiff_subset,
        fun hsub ↦ hnotmem (hsub (Finset.mem_image_of_mem _ hu₀))⟩)
  exact ⟨G', inferInstance, hfree', hP', hedge, hclass⟩

private lemma switch_all_singletons_step {n k s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) {B : Finset (Fin n)} {m : ℕ}
    {A : Fin m → Finset (Fin n)} (hP : OddComponentPartition G B A)
    (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s) {i₁ i₂ : Fin m} {v₁ : Fin n}
    (hv₁ : v₁ ∈ A i₁) (ha₁ : (A i₁).card = 1) (ha₂ : 3 ≤ (A i₂).card)
    (hmax : ∀ u ∈ Finset.univ.biUnion A, G.degree u ≤ G.degree v₁) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj),
      IsForbiddenFree G' k s ∧ G.edgeFinset.card < G'.edgeFinset.card := by
  let Aall := Finset.univ.biUnion A; let S := Aall \ {v₁}; let G' := setSwitch G S {v₁}
  have hi₁_eq : A i₁ = {v₁} := Finset.card_eq_one.mp ha₁ |>.elim fun x hx ↦ by
    have hvx : v₁ = x := Finset.mem_singleton.mp (hx ▸ hv₁); rw [hx, hvx]
  have hno : ∀ u ∈ S, ¬ G.Adj v₁ u := fun u hu ↦ by
    obtain ⟨j, -, huj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hu).1
    have hji : j ≠ i₁ := by rintro rfl; rw [hi₁_eq] at huj; exact (Finset.mem_sdiff.mp hu).2 huj
    exact hP.no_cross_adj hji.symm hv₁ huj
  have hcf' : G'.CliqueFree (k + 1) :=
    cliqueFree_setSwitch_singleton (isForbiddenFree_iff.mp hG).1 S v₁
  classical
  let f : Fin Aall.card ≃ Aall := (Fintype.equivFinOfCardEq (Fintype.card_coe Aall)).symm
  let A' : Fin Aall.card → Finset (Fin n) := fun j ↦ {(f j).1}
  have heq_v1 : ∀ {x : Fin n}, x ∈ Aall → x ∉ S → x = v₁ := fun hx hS ↦
    by_contra fun hne' ↦ hS (Finset.mem_sdiff.mpr ⟨hx, Finset.mem_singleton.not.mpr hne'⟩)
  have hP' : OddComponentPartition G' B A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun j ↦ by simp [A']⟩
    · intro j; rw [Finset.disjoint_singleton_right]
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (f j).2
      exact Finset.disjoint_left.mp (hP.disjoint_B i).symm hi
    · intro j₁ j₂ hj; rw [Function.onFun, Finset.disjoint_singleton]
      exact fun hEq ↦ hj (f.injective (Subtype.ext hEq))
    · intro v; rcases hP.cover v with hvB | ⟨i, hvi⟩
      · exact Or.inl hvB
      · exact Or.inr
          ⟨f.symm ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩⟩, by simp [A']⟩
    · intro j; dsimp only [A']; exact connected_induce_singleton G' (f j).1
    · intro j₁ j₂ hj u hu v hv
      dsimp only [A'] at hu hv; rw [Finset.mem_singleton] at hu hv
      rcases hu with rfl; rcases hv with rfl
      have hne : (f j₁).1 ≠ (f j₂).1 := fun h ↦ hj (f.injective (Subtype.ext h))
      change ¬ (setSwitch G S {v₁}).Adj (f j₁).1 (f j₂).1
      by_cases huS : (f j₁).1 ∈ S <;> by_cases hvS : (f j₂).1 ∈ S
      · simp [setSwitch_adj, huS, hvS]
      · simp only [setSwitch_adj, huS, hvS, and_false, ↓reduceIte,
          Finset.mem_singleton, exists_eq_left]
        rw [heq_v1 (f j₂).2 hvS]; exact G.loopless.irrefl v₁
      · simp only [setSwitch_adj, huS, hvS, false_and, ↓reduceIte,
          Finset.mem_singleton, exists_eq_left]
        rw [heq_v1 (f j₁).2 huS]; exact G.loopless.irrefl v₁
      · exact (hne ((heq_v1 (f j₁).2 huS).trans (heq_v1 (f j₂).2 hvS).symm)).elim
  have hfree' : IsForbiddenFree G' k s := isForbiddenFree_iff.mpr ⟨hcf',
    isMatchingFree_succ_of_oddComponentPartition_le hP' (by simp [A']; omega)⟩
  have hlt : G.edgeFinset.card < G'.edgeFinset.card := by
    have hsub := card_edgeFinset_sub_of_setSwitch_singleton hno
    have hi2_sub : A i₂ ⊆ S := fun u hu ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hu⟩, by
        rw [Finset.mem_singleton]; rintro rfl
        exact Finset.disjoint_left.mp (hP.pairwise_disjoint (by rintro rfl; omega)) hu hv₁⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hP.card_pos i₂)
    obtain ⟨z, hz, hxz⟩ := exists_adj_of_connected_two_le (hP.connected i₂) (by omega) hx
    have hmem_inter : z ∈ G.neighborFinset x ∩ S := by
      rw [Finset.mem_inter, mem_neighborFinset]; exact ⟨hxz, hi2_sub hz⟩
    have hsum_pos : (1 : ℝ) ≤ ∑ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_pos.mpr ⟨z, hmem_inter⟩)
        (Finset.single_le_sum (f := fun u ↦ ((G.neighborFinset u ∩ S).card : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) (hi2_sub hx))
    have hdeg_nn : 0 ≤ ∑ u ∈ S, ((G.degree v₁ : ℝ) - (G.degree u : ℝ)) :=
      Finset.sum_nonneg fun u hu ↦
        sub_nonneg.mpr (by exact_mod_cast hmax u (Finset.mem_sdiff.mp hu).1)
    exact_mod_cast (by linarith : (G.edgeFinset.card : ℝ) < (G'.edgeFinset.card : ℝ))
  exact ⟨G', inferInstance, hfree', hlt⟩

private lemma switch_merge_to_singleton_step {n k s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : IsForbiddenFree G k s) {B : Finset (Fin n)} {m : ℕ}
    {A : Fin m → Finset (Fin n)} (hP : OddComponentPartition G B A)
    (hsum : B.card + ∑ i, ((A i).card - 1) / 2 = s) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    {v₁ w₀ : Fin n} (hv₁ : v₁ ∈ A i₁) (hw₀ : w₀ ∈ A i₂) (ha₁ : 3 ≤ (A i₁).card)
    (ha₂ : 3 ≤ (A i₂).card)
    (hmax : ∀ u ∈ Finset.univ.biUnion A, G.degree u ≤ G.degree v₁) :
    ∃ (G' : SimpleGraph (Fin n)) (_ : DecidableRel G'.Adj) (A' : Fin m → Finset (Fin n)),
      IsForbiddenFree G' k s ∧ OddComponentPartition G' B A' ∧
        B.card + ∑ i, ((A' i).card - 1) / 2 = s ∧
        G.edgeFinset.card ≤ G'.edgeFinset.card ∧ isoCount m A' = isoCount m A + 1 := by
  let S := A i₂ \ {w₀}; let G' := setSwitch G S {v₁}
  let A' : Fin m → Finset (Fin n) :=
    fun i ↦ if i = i₁ then A i₁ ∪ S else if i = i₂ then {w₀} else A i
  have hno : ∀ u ∈ S, ¬ G.Adj v₁ u := fun u hu ↦
    hP.no_cross_adj hne hv₁ (Finset.mem_sdiff.mp hu).1
  have hcf' : G'.CliqueFree (k + 1) :=
    cliqueFree_setSwitch_singleton (isForbiddenFree_iff.mp hG).1 S v₁
  have hS_sub : S ⊆ A i₂ := Finset.sdiff_subset
  have hA'_sub_S : ∀ j, A' j \ S ⊆ A j := fun j x hx ↦ by
    rw [Finset.mem_sdiff] at hx
    by_cases h1 : j = i₁ <;> [subst h1; by_cases h2 : j = i₂ <;> [subst h2; skip]]
    · simp only [A', ↓reduceIte, Finset.mem_union] at hx; exact hx.1.resolve_right hx.2
    · simp only [A', h1, ↓reduceIte, Finset.mem_singleton] at hx; exact hx.1 ▸ hw₀
    · simp only [A', h1, h2, ↓reduceIte] at hx; exact hx.1
  have hmem_S_eq : ∀ {j : Fin m} {x : Fin n}, x ∈ A' j → x ∈ S → j = i₁ := fun {j x} hxj hxS ↦ by
    by_contra h1
    by_cases h2 : j = i₂
    · subst h2; simp only [A', h1, ↓reduceIte, Finset.mem_singleton] at hxj
      exact (Finset.mem_sdiff.mp hxS).2 (Finset.mem_singleton.mpr hxj)
    · simp only [A', h1, h2, ↓reduceIte] at hxj
      exact Finset.disjoint_left.mp (hP.pairwise_disjoint h2) hxj (hS_sub hxS)
  have hdisj1 : Disjoint (A i₁) S := (hP.pairwise_disjoint hne).mono_right hS_sub
  have hScard : S.card = (A i₂).card - 1 := by
    simp [S, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw₀)]
  have hP' : OddComponentPartition G' B A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h1 : i = i₁
      · subst h1; simpa only [A', ↓reduceIte, Finset.disjoint_union_right] using
          ⟨hP.disjoint_B i, (hP.disjoint_B i₂).mono_right hS_sub⟩
      · by_cases h2 : i = i₂
        · subst h2; simpa only [A', h1, ↓reduceIte] using
            (hP.disjoint_B i).mono_right (Finset.singleton_subset_iff.mpr hw₀)
        · simpa only [A', h1, h2, ↓reduceIte] using hP.disjoint_B i
    · intro j₁ j₂ hj; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
      by_cases hxS : x ∈ S
      · exact hj ((hmem_S_eq hx1 hxS).trans (hmem_S_eq hx2 hxS).symm)
      · exact Finset.disjoint_left.mp (hP.pairwise_disjoint hj)
          (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hx1, hxS⟩))
          (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hx2, hxS⟩))
    · intro v; rcases hP.cover v with hvB | ⟨i, hvi⟩
      · exact Or.inl hvB
      · by_cases h1 : i = i₁
        · subst h1; exact Or.inr ⟨i, by simp [A', hvi]⟩
        · by_cases h2 : i = i₂
          · subst h2; by_cases hvw : v = w₀
            · exact Or.inr ⟨i, by simp [A', h1, hvw]⟩
            · exact Or.inr ⟨i₁, by simp [A', S, hvi, hvw]⟩
          · exact Or.inr ⟨i, by simp [A', h1, h2, hvi]⟩
    · intro i
      by_cases h1 : i = i₁
      · subst h1; let Uset : Finset (Fin n) := A i ∪ S
        rw [show A' i = Uset by simp [A', Uset]]
        obtain ⟨z, hzA, hvz⟩ := exists_adj_of_connected_two_le (hP.connected i) (by omega) hv₁
        have hz_notS : z ∉ S := Finset.disjoint_left.mp hdisj1 hzA
        have hzU : z ∈ (Uset : Set (Fin n)) := Finset.mem_coe.mpr (Finset.mem_union_left _ hzA)
        have hreach_z : ∀ x : (Uset : Set (Fin n)),
            (G'.induce (Uset : Set (Fin n))).Reachable x ⟨z, hzU⟩ := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxS
          · obtain ⟨p⟩ := (hP.connected i).preconnected ⟨x, hxA⟩ ⟨z, hzA⟩
            exact ⟨p.map (⟨fun y ↦ ⟨y.1, Finset.mem_coe.mpr (Finset.mem_union_left _ y.2)⟩,
              fun {a b} hab ↦ by
                change G'.Adj a.1 b.1
                simp only [G', setSwitch_adj, Finset.disjoint_left.mp hdisj1 a.2,
                  Finset.disjoint_left.mp hdisj1 b.2, and_self, ↓reduceIte]; exact hab⟩ :
              G.induce (A i : Set (Fin n)) →g G'.induce (Uset : Set (Fin n)))⟩
          · refine Adj.reachable ?_; change G'.Adj x z
            simp only [G', setSwitch_adj, hxS, hz_notS, and_false, ↓reduceIte]
            exact ⟨v₁, Finset.mem_singleton_self v₁, hvz⟩
        have : Nonempty (Uset : Set (Fin n)) := ⟨⟨z, hzU⟩⟩
        exact ⟨fun x y ↦ (hreach_z x).trans (hreach_z y).symm⟩
      · by_cases h2 : i = i₂
        · rw [show A' i = {w₀} by simp [A', h2, hne.symm]]; exact connected_induce_singleton G' w₀
        · have hdisj : Disjoint (A i) S := (hP.pairwise_disjoint h2).mono_right hS_sub
          rw [show A' i = A i by simp [A', h1, h2], show G'.induce (A i : Set (Fin n)) =
            G.induce (A i : Set (Fin n)) by
              ext ⟨x, hx⟩ ⟨y, hy⟩
              simp only [comap_adj, Function.Embedding.coe_subtype, G', setSwitch_adj,
                Finset.disjoint_left.mp hdisj hx, Finset.disjoint_left.mp hdisj hy,
                and_self, ↓reduceIte]]
          exact hP.connected i
    · intro j₁ j₂ hj u hu v hv hadj
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · simp [G', setSwitch_adj, huS, hvS] at hadj
      · obtain rfl := hmem_S_eq hu huS
        simp only [G', setSwitch_adj, huS, hvS, and_false, ↓reduceIte] at hadj
        obtain ⟨x, hx, hxv⟩ := hadj; rw [Finset.mem_singleton.mp hx] at hxv
        exact hP.no_cross_adj hj hv₁ (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)) hxv
      · obtain rfl := hmem_S_eq hv hvS
        simp only [G', setSwitch_adj, huS, hvS, false_and, ↓reduceIte] at hadj
        obtain ⟨x, hx, hxu⟩ := hadj; rw [Finset.mem_singleton.mp hx] at hxu
        exact hP.no_cross_adj hj.symm hv₁ (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hu, huS⟩)) hxu
      · simp only [G', setSwitch_adj, huS, hvS, and_self, ↓reduceIte] at hadj
        exact hP.no_cross_adj hj (hA'_sub_S j₁ (Finset.mem_sdiff.mpr ⟨hu, huS⟩))
          (hA'_sub_S j₂ (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)) hadj
    · intro i
      by_cases h1 : i = i₁
      · subst h1; simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1, hScard]
        obtain ⟨q₁, _⟩ := hP.odd_card i; obtain ⟨q₂, _⟩ := hP.odd_card i₂
        exact ⟨q₁ + q₂, by omega⟩
      · by_cases h2 : i = i₂
        · subst h2; simp [A', h1]
        · simp only [A', h1, h2, ↓reduceIte]; exact hP.odd_card i
  have hsum' : B.card + ∑ i, ((A' i).card - 1) / 2 = s := by
    have hc1 : (A' i₁).card = (A i₁).card + ((A i₂).card - 1) := by
      simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1, hScard]
    have hc2 : (A' i₂).card = 1 := by simp [A', hne.symm]
    obtain ⟨q₁, _⟩ := hP.odd_card i₁; obtain ⟨q₂, _⟩ := hP.odd_card i₂
    have hsplit : ∀ f : Fin m → ℕ,
        ∑ i, f i = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i := fun f ↦ by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]; ring
    have htail : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ((A' i).card - 1) / 2 =
        ∑ i ∈ (Finset.univ.erase i₁).erase i₂, ((A i).card - 1) / 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [A', (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
    rw [hsplit (fun i ↦ ((A' i).card - 1) / 2), htail,
      show ((A' i₁).card - 1) / 2 + ((A' i₂).card - 1) / 2 =
        ((A i₁).card - 1) / 2 + ((A i₂).card - 1) / 2 by rw [hc1, hc2]; omega,
      ← hsplit (fun i ↦ ((A i).card - 1) / 2)]; exact hsum
  have hfree' : IsForbiddenFree G' k s :=
    isForbiddenFree_iff.mpr ⟨hcf', isMatchingFree_succ_of_oddComponentPartition hP' hsum'⟩
  have hedge : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    have hsub := card_edgeFinset_sub_of_setSwitch_singleton hno
    have h1 : 0 ≤ ∑ u ∈ S, ((G.degree v₁ : ℝ) - (G.degree u : ℝ)) :=
      Finset.sum_nonneg fun u hu ↦ sub_nonneg.mpr
        (by exact_mod_cast hmax u (Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, hS_sub hu⟩))
    have h2 : 0 ≤ ∑ u ∈ S, ((G.neighborFinset u ∩ S).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact_mod_cast (by linarith : (G.edgeFinset.card : ℝ) ≤ (G'.edgeFinset.card : ℝ))
  have hiso : isoCount m A' = isoCount m A + 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ (A' i).card = 1) =
        insert i₂ (Finset.univ.filter fun i : Fin m ↦ (A i).card = 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h1 : i = i₁
      · subst h1; have hcard1 : 3 ≤ (A' i).card := by
          simp only [A', ↓reduceIte, Finset.card_union_of_disjoint hdisj1]; omega
        refine ⟨fun h ↦ by omega, ?_⟩
        rintro (rfl | _) <;> [exact (hne rfl).elim; omega]
      · by_cases h2 : i = i₂
        · subst h2; simp [A', hne.symm]
        · simp [A', h1, h2]
    rw [isoCount, isoCount, hfilt, Finset.card_insert_of_notMem (by simp; omega)]
  exact ⟨G', inferInstance, A', hfree', hP', hsum', hedge, hiso⟩

private lemma score_lt_sq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {B : Finset (Fin n)} {m : ℕ} {A : Fin m → Finset (Fin n)} (hP : OddComponentPartition G B A) :
    (n + 1) * isoCount m A + (n - classCount G B) < (n + 1) * (n + 1) := by
  have h1 : (n + 1) * isoCount m A ≤ (n + 1) * n :=
    Nat.mul_le_mul_left _ (by simpa [Fintype.card_fin] using isoCount_le_card hP)
  have h2 : n - classCount G B ≤ n := Nat.sub_le _ _
  have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
  omega

private lemma exists_optimal_partition {n k s : ℕ} (hk : 2 ≤ k) (hn : 2 * s + 1 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (m : ℕ) (A : Fin m → Finset (Fin n)),
      IsForbiddenFree G k s ∧
      (let := Classical.decRel G.Adj; G.edgeFinset.card = exCliqueMatching n k s) ∧
      OddComponentPartition G B A ∧
      B.card + ∑ i, ((A i).card - 1) / 2 = s ∧
      (∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w →
        (let := Classical.decRel G.Adj; G.neighborFinset u = G.neighborFinset w)) ∧
      (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → (A i₁).card = 1 ∨ (A i₂).card = 1) := by
  classical
  let valid (sc : ℕ) : Prop :=
    ∃ (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (m : ℕ) (A : Fin m → Finset (Fin n)),
      IsForbiddenFree G k s ∧ G.edgeFinset.card = exCliqueMatching n k s ∧
      OddComponentPartition G B A ∧ B.card + ∑ i, ((A i).card - 1) / 2 = s ∧
      sc = (n + 1) * isoCount m A + (n - classCount G B)
  let S : Finset ℕ := (Finset.range ((n + 1) * (n + 1))).filter valid
  have hS_ne : S.Nonempty := by
    obtain ⟨G₀, hG₀_free, hG₀_card⟩ := exists_exCliqueMatching_eq (n := n) (k := k) (s := s)
      (by omega)
    obtain ⟨B₀, m₀, A₀, hP₀, hsum₀⟩ := (isMatchingFree_succ_iff_exists_oddComponentPartition
      (by rw [Fintype.card_fin]; omega)).mp (isForbiddenFree_iff.mp hG₀_free).2
    exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (score_lt_sq hP₀),
      G₀, B₀, m₀, A₀, hG₀_free, (card_edgeFinset_congr G₀ _ _).trans hG₀_card, hP₀, hsum₀, rfl⟩⟩
  let scMax := S.max' hS_ne
  obtain ⟨G, B, m, A, hGfree, hGcard, hP, hsum, hsc⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hmax_val : ∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (B' : Finset (Fin n))
      (m' : ℕ) (A' : Fin m' → Finset (Fin n)),
      IsForbiddenFree G' k s → G'.edgeFinset.card = exCliqueMatching n k s →
      OddComponentPartition G' B' A' → B'.card + ∑ i, ((A' i).card - 1) / 2 = s →
      (n + 1) * isoCount m' A' + (n - classCount G' B') ≤ scMax := by
    intro G' dG' B' m' A' h1 h2 h3 h4
    refine Finset.le_max' S _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (score_lt_sq h3), G', B', m', A', h1,
        (card_edgeFinset_congr G' _ _).trans h2, h3, h4,
        congrArg _ (congrArg (n - ·) (classCount_congr G' dG' _ B'))⟩)
  have hclass_le : classCount G B ≤ n := by simpa [Fintype.card_fin] using classCount_le_card G B
  have hclaim1 : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w := by
    have hstep : ∀ {u w : Fin n}, u ∈ B → w ∈ B → G.neighborFinset u ≠ G.neighborFinset w →
        ¬ G.Adj u w → G.degree u ≤ G.degree w → False := by
      intro u w hu hw hne hnoadj hdeg
      obtain ⟨G', dG', h1, h2, h3, h4⟩ := switch_classes_step hGfree hP hsum hu hw hne hnoadj hdeg
      have hcard' : G'.edgeFinset.card = exCliqueMatching n k s :=
        le_antisymm (card_edgeFinset_le_exCliqueMatching G' h1) (by omega)
      have hle_sc := hmax_val G' B m A h1 hcard' h2 hsum
      dsimp only [scMax] at hle_sc; rw [hsc] at hle_sc; omega
    intro u hu w hw hnoadj; by_contra hne
    rcases le_total (G.degree u) (G.degree w) with hdeg | hdeg
    · exact hstep hu hw hne hnoadj hdeg
    · exact hstep hw hu (Ne.symm hne) (fun h ↦ hnoadj h.symm) hdeg
  have hclaim2 : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → (A i₁).card = 1 ∨ (A i₂).card = 1 := by
    intro j₁ j₂ hne; by_contra hnot; rw [not_or] at hnot
    have hj1_ge : 3 ≤ (A j₁).card := by obtain ⟨q, _⟩ := hP.odd_card j₁; omega
    have hj2_ge : 3 ≤ (A j₂).card := by obtain ⟨q, _⟩ := hP.odd_card j₂; omega
    let Aall := Finset.univ.biUnion A
    have hAall_ne : Aall.Nonempty :=
      let ⟨x, hx⟩ := Finset.card_pos.mp (hP.card_pos j₁)
      ⟨x, Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _, hx⟩⟩
    obtain ⟨v₁, hv₁_all, hv₁_max⟩ := Finset.exists_max_image Aall (fun v ↦ G.degree v) hAall_ne
    obtain ⟨i₁, -, hv₁⟩ := Finset.mem_biUnion.mp hv₁_all
    by_cases hi1_one : (A i₁).card = 1
    · obtain ⟨G', dG', h1, hlt⟩ :=
        switch_all_singletons_step hGfree hP hsum hv₁ hi1_one hj1_ge hv₁_max
      have hle := card_edgeFinset_le_exCliqueMatching G' h1; omega
    · have hi1_ge : 3 ≤ (A i₁).card := by obtain ⟨q, _⟩ := hP.odd_card i₁; omega
      obtain ⟨i₂, hi2_ne, hi2_ge⟩ : ∃ i₂ : Fin m, i₁ ≠ i₂ ∧ 3 ≤ (A i₂).card := by
        by_cases h : i₁ = j₁ <;> [exact ⟨j₂, h ▸ hne, hj2_ge⟩; exact ⟨j₁, h, hj1_ge⟩]
      obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (hP.card_pos i₂)
      obtain ⟨G', dG', A', h1, h2, h3, h4, h5⟩ :=
        switch_merge_to_singleton_step hGfree hP hsum hi2_ne hv₁ hw₀ hi1_ge hi2_ge hv₁_max
      have hcard' : G'.edgeFinset.card = exCliqueMatching n k s :=
        le_antisymm (card_edgeFinset_le_exCliqueMatching G' h1) (by omega)
      have hle_sc := hmax_val G' B m A' h1 hcard' h2 h3
      dsimp only [scMax] at hle_sc; rw [hsc, h5] at hle_sc
      have : (n + 1) * (isoCount m A + 1) = (n + 1) * isoCount m A + (n + 1) := by ring
      omega
  exact ⟨G, B, m, A, hGfree, hGcard, hP, hsum, hclaim1, hclaim2⟩

private lemma card_edgeIn_le_induce {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet]
    [DecidablePred fun e : Sym2 V ↦ ∀ v ∈ e, v ∈ S] :
    (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card ≤
      (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have hsub : (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S) ⊆
      (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he; rw [Finset.mem_filter, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have hu : u ∈ S := he.2 u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := he.2 v (Sym2.mem_mk_right u v)
    refine Finset.mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    rw [mem_edgeFinset]; exact he.1
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private lemma card_edgeCross_le {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    {X Y : Finset V} (hdisj : Disjoint X Y)
    [DecidablePred fun e : Sym2 V ↦ (∃ x ∈ X, x ∈ e) ∧ (∃ y ∈ Y, y ∈ e)]
    [DecidablePred fun p : V × V ↦ G.Adj p.1 p.2] :
    (G.edgeFinset.filter fun e ↦ (∃ x ∈ X, x ∈ e) ∧ (∃ y ∈ Y, y ∈ e)).card ≤
      ((X ×ˢ Y).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
  classical
  let P := (X ×ˢ Y).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hsub : (G.edgeFinset.filter fun e ↦ (∃ x ∈ X, x ∈ e) ∧ (∃ y ∈ Y, y ∈ e)) ⊆
      P.image (fun p : V × V ↦ s(p.1, p.2)) := by
    intro e he; obtain ⟨heE, ⟨x, hxX, hxe⟩, ⟨y, hyY, hye⟩⟩ := Finset.mem_filter.mp he
    rw [mem_edgeFinset] at heE
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := heE
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxX (h ▸ hyY)
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · have hyv : y = v := (Sym2.mem_iff.mp hye).resolve_left (Ne.symm hxy); subst hyv
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, hadj⟩, rfl⟩
    · have hyu : y = u := (Sym2.mem_iff.mp hye).resolve_right (Ne.symm hxy); subst hyu
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxX, hyY⟩, hadj.symm⟩, Sym2.eq_swap⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private lemma cliqueFree_induce_of_classes {n k : ℕ} (hk : 1 ≤ k)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {B' : Finset (Fin n)}
    (hlim : (B'.image fun v ↦ G.neighborFinset v).card ≤ k - 1) :
    (G.induce (B' : Set (Fin n))).CliqueFree k := by
  intro t ht
  have hinj : Set.InjOn (fun x : (B' : Set (Fin n)) ↦ G.neighborFinset x.1) (t : Set _) := by
    intro x hx y hy hEq; dsimp only at hEq; by_contra hne
    have hadj : (G.induce (B' : Set (Fin n))).Adj x y := ht.1 hx hy hne
    have hmem : y.1 ∈ G.neighborFinset x.1 := by rw [mem_neighborFinset]; exact hadj
    rw [hEq, mem_neighborFinset] at hmem; exact G.loopless.irrefl y.1 hmem
  have himg_sub : t.image (fun x : (B' : Set (Fin n)) ↦ G.neighborFinset x.1) ⊆
      B'.image (fun v ↦ G.neighborFinset v) := fun C hC ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_image_of_mem (fun v ↦ G.neighborFinset v) x.2
  have hle : t.card ≤ (B'.image fun v ↦ G.neighborFinset v).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg_sub
  have htcard : t.card = k := ht.card_eq
  omega

private lemma card_edges_touching_B_le {n k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hcf : G.CliqueFree (k + 1)) (B : Finset (Fin n))
    (hclaim1 : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w → G.neighborFinset u = G.neighborFinset w) :
    ∃ x' ≤ B.card, (G.edgeFinset.filter fun e ↦ ∃ u ∈ B, u ∈ e).card ≤
      turanNumber x' (k - 1) + x' * (n - x') := by
  classical
  let 𝒞 := B.image fun v ↦ G.neighborFinset v
  have hrep : ∀ C ∈ 𝒞, ∃ u ∈ B, G.neighborFinset u = C := fun C hC ↦ Finset.mem_image.mp hC
  choose rep hrep_B hrep_eq using fun C (hC : C ∈ 𝒞) ↦ hrep C hC
  have hK_clique : ∀ (𝒞' : Finset (Finset (Fin n))) (hsub : 𝒞' ⊆ 𝒞),
      (𝒞'.attach.image fun C ↦ rep C.1 (hsub C.2)).card = 𝒞'.card ∧
        G.IsClique (𝒞'.attach.image fun C ↦ rep C.1 (hsub C.2) : Set (Fin n)) := by
    intro 𝒞' hsub
    have hinj : Function.Injective (fun C : {x // x ∈ 𝒞'} ↦ rep C.1 (hsub C.2)) := by
      intro C₁ C₂ hEq; dsimp only at hEq
      have h1 := hrep_eq C₁.1 (hsub C₁.2); have h2 := hrep_eq C₂.1 (hsub C₂.2)
      rw [hEq, h2] at h1; exact Subtype.ext h1.symm
    refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach], ?_⟩
    intro u hu v hv huv
    obtain ⟨C₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨C₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hCne : C₁.1 ≠ C₂.1 :=
      fun h ↦ huv (congrArg (fun C : {x // x ∈ 𝒞'} ↦ rep C.1 (hsub C.2)) (Subtype.ext h))
    by_contra hnoadj
    have hEq := hclaim1 _ (hrep_B C₁.1 (hsub C₁.2)) _ (hrep_B C₂.1 (hsub C₂.2)) hnoadj
    rw [hrep_eq, hrep_eq] at hEq; exact hCne hEq
  have hC_le : 𝒞.card ≤ k := by
    by_contra! hk_lt
    obtain ⟨𝒞', h𝒞'_sub, h𝒞'_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hk_lt)
    obtain ⟨hcard, hclq⟩ := hK_clique 𝒞' h𝒞'_sub
    exact hcf _ ⟨hclq, by rw [hcard, h𝒞'_card]⟩
  have hEin_of : ∀ (S : Finset (Fin n)), (S.image fun v ↦ G.neighborFinset v).card ≤ k - 1 →
      (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card ≤ turanNumber S.card (k - 1) := by
    intro S hS
    have hcfS : (G.induce (S : Set (Fin n))).CliqueFree ((k - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]; exact cliqueFree_induce_of_classes (by omega) hS
    have h1 := card_edgeIn_le_induce G S; have h2 := hcfS.card_edgeFinset_le
    have hcardS : Fintype.card (S : Set (Fin n)) = S.card := by convert Fintype.card_coe S
    rw [hcardS] at h2; exact le_trans h1 h2
  let Aall := Finset.univ \ B
  have hdisj_BA : Disjoint B Aall := disjoint_sdiff_self_right
  have hAall_card : Aall.card = n - B.card := by
    simp [Aall, Finset.card_sdiff_of_subset (Finset.subset_univ B)]
  by_cases hC_lt : 𝒞.card ≤ k - 1
  · refine ⟨B.card, le_rfl, ?_⟩
    have hEin := hEin_of B hC_lt
    have hEcross : (G.edgeFinset.filter fun e ↦ (∃ x ∈ B, x ∈ e) ∧ (∃ y ∈ Aall, y ∈ e)).card ≤
        B.card * (n - B.card) :=
      (card_edgeCross_le G hdisj_BA).trans
        ((Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_product, hAall_card]))
    have hEB_sub : (G.edgeFinset.filter fun e ↦ ∃ u ∈ B, u ∈ e) ⊆
        (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ B) ∪
          (G.edgeFinset.filter fun e ↦ (∃ x ∈ B, x ∈ e) ∧ (∃ y ∈ Aall, y ∈ e)) := by
      intro e he; obtain ⟨heE, u, huB, hue⟩ := Finset.mem_filter.mp he
      by_cases hall : ∀ v ∈ e, v ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hall⟩)
      · push Not at hall; obtain ⟨v, hve, hvB⟩ := hall
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨heE, ⟨u, huB, hue⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩, hve⟩⟩)
    exact (Finset.card_le_card hEB_sub).trans
      ((Finset.card_union_le _ _).trans (add_le_add hEin hEcross))
  · have hC_eq : 𝒞.card = k := by omega
    have hC_ne : 𝒞.Nonempty := Finset.card_pos.mp (by omega)
    let partOf (C : Finset (Fin n)) : Finset (Fin n) := B.filter fun u ↦ G.neighborFinset u = C
    obtain ⟨C₀, hC₀_mem, hC₀_min⟩ := Finset.exists_min_image 𝒞 (fun C ↦ (partOf C).card) hC_ne
    let B₀ := partOf C₀; let B' := B \ B₀
    have hB₀_sub : B₀ ⊆ B := Finset.filter_subset _ _
    have hB'_card : B'.card = B.card - B₀.card := Finset.card_sdiff_of_subset hB₀_sub
    refine ⟨B'.card, by rw [hB'_card]; exact Nat.sub_le _ _, ?_⟩
    have hC_B'_sub : (B'.image fun v ↦ G.neighborFinset v) ⊆ 𝒞.erase C₀ := fun C hC ↦ by
      obtain ⟨u, huB', rfl⟩ := Finset.mem_image.mp hC; rw [Finset.mem_sdiff] at huB'
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ huB'.2 (Finset.mem_filter.mpr ⟨huB'.1, h⟩), Finset.mem_image_of_mem _ huB'.1⟩
    have hEin := hEin_of B'
      ((Finset.card_le_card hC_B'_sub).trans_eq (by rw [Finset.card_erase_of_mem hC₀_mem, hC_eq]))
    have hEcross_B : (G.edgeFinset.filter fun e ↦ (∃ x ∈ B', x ∈ e) ∧ (∃ y ∈ B₀, y ∈ e)).card ≤
        B'.card * B₀.card :=
      (card_edgeCross_le G disjoint_sdiff_self_left).trans
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
    have hAall_deg : ∀ v ∈ Aall, (G.neighborFinset v ∩ B).card ≤ B'.card := by
      intro v hv
      have hmiss : ∃ C ∈ 𝒞, ∀ u ∈ partOf C, ¬ G.Adj v u := by
        by_contra hnot; push Not at hnot
        let K := 𝒞.attach.image fun C ↦ rep C.1 C.2
        obtain ⟨hK_card, hK_clq⟩ := hK_clique 𝒞 Finset.Subset.rfl
        have hv_not : v ∉ K := fun hmem ↦ by
          obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_sdiff.mp hv).2 (hrep_B C.1 C.2)
        have hadj_v : ∀ C : {x // x ∈ 𝒞}, G.Adj v (rep C.1 C.2) := fun C ↦ by
          obtain ⟨u, hu, hvu⟩ := hnot C.1 C.2
          have hm : v ∈ G.neighborFinset u := by rw [mem_neighborFinset]; exact hvu.symm
          rw [(Finset.mem_filter.mp hu).2, ← hrep_eq C.1 C.2, mem_neighborFinset] at hm
          exact hm.symm
        refine hcf (insert v K) ⟨?_, by rw [Finset.card_insert_of_notMem hv_not, hK_card, hC_eq]⟩
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp
            ((Finset.mem_insert.mp (Finset.mem_coe.mp hy)).resolve_left (Ne.symm hxy))
          exact hadj_v C
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
          · obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hx'; exact (hadj_v C).symm
          · exact hK_clq hx' hy' hxy
      obtain ⟨C, hC_mem, hC_no⟩ := hmiss
      have hsub : G.neighborFinset v ∩ B ⊆ B \ partOf C := fun u hu ↦ by
        rw [Finset.mem_inter, mem_neighborFinset] at hu
        exact Finset.mem_sdiff.mpr ⟨hu.2, fun hup ↦ hC_no u hup hu.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hB'_card]
      exact Nat.sub_le_sub_left (hC₀_min C hC_mem) B.card
    have hEcross_A : (G.edgeFinset.filter fun e ↦ (∃ x ∈ B, x ∈ e) ∧ (∃ y ∈ Aall, y ∈ e)).card ≤
        (n - B.card) * B'.card := by
      have hprod_eq : ((B ×ˢ Aall).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).card =
          ∑ v ∈ Aall, (G.neighborFinset v ∩ B).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [← Finset.card_filter]; congr 1; ext u
        simp [Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
      exact (card_edgeCross_le G hdisj_BA).trans (hprod_eq ▸
        (Finset.sum_le_sum hAall_deg).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, hAall_card]))
    have hEB_sub : (G.edgeFinset.filter fun e ↦ ∃ u ∈ B, u ∈ e) ⊆
        (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ B') ∪
          (G.edgeFinset.filter fun e ↦ (∃ x ∈ B', x ∈ e) ∧ (∃ y ∈ B₀, y ∈ e)) ∪
          (G.edgeFinset.filter fun e ↦ (∃ x ∈ B, x ∈ e) ∧ (∃ y ∈ Aall, y ∈ e)) := by
      intro e he; obtain ⟨heE, u, huB, hue⟩ := Finset.mem_filter.mp he
      by_cases hall : ∀ v ∈ e, v ∈ B
      · by_cases hall' : ∀ v ∈ e, v ∈ B'
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, hall'⟩))
        · push Not at hall'; obtain ⟨y, hye, hyB'⟩ := hall'
          have hyB₀ : y ∈ B₀ := by_contra fun hn0 ↦ hyB' (Finset.mem_sdiff.mpr ⟨hall y hye, hn0⟩)
          have hnotB0 : ∀ z₁ z₂ : Fin n, z₁ ∈ B₀ → G.Adj z₁ z₂ → z₂ ∉ B₀ := fun z₁ z₂ h1 h12 h2 ↦
            have hm : z₂ ∈ G.neighborFinset z₁ := by rw [mem_neighborFinset]; exact h12
            G.loopless.irrefl z₂ (by rw [(Finset.mem_filter.mp h1).2,
              ← (Finset.mem_filter.mp h2).2, mem_neighborFinset] at hm; exact hm)
          have hadj_B0 : ∃ x ∈ e, x ∈ B' := by
            rw [mem_edgeFinset] at heE; induction e using Sym2.ind with | _ a b =>
            have hab : G.Adj a b := heE
            rcases Sym2.mem_iff.mp hye with rfl | rfl
            · exact ⟨b, Sym2.mem_mk_right y b, Finset.mem_sdiff.mpr
                ⟨hall b (Sym2.mem_mk_right y b), hnotB0 y b hyB₀ hab⟩⟩
            · exact ⟨a, Sym2.mem_mk_left a y, Finset.mem_sdiff.mpr
                ⟨hall a (Sym2.mem_mk_left a y), hnotB0 y a hyB₀ hab.symm⟩⟩
          obtain ⟨x, hxe, hxB'⟩ := hadj_B0
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨heE, ⟨x, hxB', hxe⟩, ⟨y, hyB₀, hye⟩⟩))
      · push Not at hall; obtain ⟨v, hve, hvB⟩ := hall
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨heE, ⟨u, huB, hue⟩, ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvB⟩, hve⟩⟩)
    have hmul_eq : B'.card * B₀.card + (n - B.card) * B'.card = B'.card * (n - B'.card) := by
      have hB_le : B.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ B
      have hB₀_le : B₀.card ≤ B.card := Finset.card_le_card hB₀_sub
      zify [hB₀_le, hB_le, show B'.card ≤ n by omega]
      zify [hB₀_le] at hB'_card; rw [hB'_card]; ring
    have hcu := (Finset.card_le_card hEB_sub).trans
      ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
    calc (G.edgeFinset.filter fun e ↦ ∃ u ∈ B, u ∈ e).card
        ≤ turanNumber B'.card (k - 1) + B'.card * B₀.card + (n - B.card) * B'.card := by omega
      _ = turanNumber B'.card (k - 1) + B'.card * (n - B'.card) := by rw [add_assoc, hmul_eq]

end SwitchingAndStructure

section MainTheorem

private lemma exists_comp_of_edge_disjoint_B {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (hP : OddComponentPartition G B A) {e : Sym2 V} (heE : e ∈ G.edgeSet)
    (hnoB : ¬ ∃ u ∈ B, u ∈ e) :
    ∃ j : Fin m, (∀ v ∈ e, v ∈ A j) ∧ 2 ≤ (A j).card := by
  induction e using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := heE
  have hxB : x ∉ B := fun hx ↦ hnoB ⟨x, hx, Sym2.mem_mk_left x y⟩
  have hyB : y ∉ B := fun hy ↦ hnoB ⟨y, hy, Sym2.mem_mk_right x y⟩
  obtain ⟨jx, hxj⟩ := (hP.cover x).resolve_left hxB
  obtain ⟨jy, hyj⟩ := (hP.cover y).resolve_left hyB
  have hjxy : jx = jy := by by_contra hne; exact hP.no_cross_adj hne hxj hyj hxy
  subst hjxy
  refine ⟨jx, fun v hv ↦ ?_, Finset.one_lt_card.mpr ⟨x, hxj, y, hyj, hxy.ne⟩⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

/-- **Alon–Frankl Theorem**: for `2 ≤ k` and `2 * s + 1 ≤ n`,
`ex(n, {K_{k+1}, M_{s+1}}) = max(|E(T_k(2s+1))|, |E(G_k(n, s))|)`. -/
theorem alon_frankl_ex {n k s : ℕ} (hk : 2 ≤ k) (hn : 2 * s + 1 ≤ n) :
    exCliqueMatching n k s =
      max (turanNumber (2 * s + 1) k) (extremalGraph k n s).edgeFinset.card := by
  apply le_antisymm
  · rw [card_edgeFinset_extremalGraph hk (by omega : s ≤ n)]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · refine exCliqueMatching_le fun G dG hG ↦ ?_
      have hemp : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
        (isMatchingFree_iff.mp (isForbiddenFree_iff.mp hG).2) ⟨{e},
          ⟨fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact mem_edgeFinset.mp he,
           fun x hx y hy hxy ↦ by
             rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
             exact (hxy (hx.trans hy.symm)).elim⟩, Finset.card_singleton e⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · classical
      obtain ⟨G, B, m, A, hGfree, hGcard, hP, hsum, hclaim1, hclaim2⟩ :=
        exists_optimal_partition hk hn
      rw [← hGcard]
      let E_B := G.edgeFinset.filter fun e ↦ ∃ u ∈ B, u ∈ e
      let E_A := G.edgeFinset.filter fun e ↦ ¬ ∃ u ∈ B, u ∈ e
      have hpart : G.edgeFinset.card = E_B.card + E_A.card :=
        (Finset.card_filter_add_card_filter_not (fun e ↦ ∃ u ∈ B, u ∈ e)
          (s := G.edgeFinset)).symm
      obtain ⟨x', hx'_le, hx'_bound⟩ :=
        card_edges_touching_B_le hk (isForbiddenFree_iff.mp hGfree).1 B hclaim1
      have hEB_le : E_B.card ≤ turanNumber B.card (k - 1) + B.card * (n - B.card) :=
        le_trans hx'_bound (turanNumber_add_mul_sub_mono hx'_le (by omega : B.card ≤ s) hn)
      by_cases hbig : ∃ i₁ : Fin m, 3 ≤ (A i₁).card
      · obtain ⟨i₁, hi₁⟩ := hbig
        let c := ((A i₁).card - 1) / 2
        have hc : 1 ≤ c := by dsimp only [c]; omega
        have ha₁_eq : (A i₁).card = 2 * c + 1 := by obtain ⟨q, _⟩ := hP.odd_card i₁; omega
        have htail_zero : ∑ i ∈ Finset.univ.erase i₁, ((A i).card - 1) / 2 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rcases hclaim2 i₁ j (Finset.mem_erase.mp hj).1.symm with h1 | h1
              <;> [omega; simp [h1]]
        have hbc : B.card + c = s := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ((A i).card - 1) / 2)
            (Finset.mem_univ i₁), htail_zero, add_zero] at hsum; exact hsum
        have hEA_in : E_A ⊆ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ A i₁ := fun e he ↦ by
          obtain ⟨heE, hnoB⟩ := Finset.mem_filter.mp he
          obtain ⟨j, hj_mem, hj_card⟩ :=
            exists_comp_of_edge_disjoint_B hP (mem_edgeFinset.mp heE) hnoB
          have hji : j = i₁ := by
            by_contra hne
            have h1 := (hclaim2 i₁ j (Ne.symm hne)).resolve_left (by omega); omega
          subst hji; exact Finset.mem_filter.mpr ⟨heE, hj_mem⟩
        have hcf_Ai₁ : (G.induce (A i₁ : Set (Fin n))).CliqueFree (k + 1) :=
          (isForbiddenFree_iff.mp hGfree).1.comap
            (Embedding.induce (A i₁ : Set (Fin n))).isContained
        have hEA_le : E_A.card ≤ turanNumber (2 * c + 1) k := by
          have h1 := le_trans (Finset.card_le_card hEA_in) (card_edgeIn_le_induce G (A i₁))
          have h2 := hcf_Ai₁.card_edgeFinset_le
          rw [show Fintype.card (A i₁ : Set (Fin n)) = 2 * c + 1 by
            rw [← ha₁_eq]; convert Fintype.card_coe (A i₁)] at h2
          exact le_trans h1 h2
        rw [hpart]; exact le_trans (add_le_add hEB_le hEA_le) (turan_bound_le_max hk hc hbc hn)
      · push Not at hbig
        have hall1 : ∀ i : Fin m, (A i).card = 1 := fun i ↦ by
          have hlt := hbig i; obtain ⟨q, _⟩ := hP.odd_card i; omega
        have hbs : B.card = s := by
          rw [Finset.sum_eq_zero (fun i _ ↦ by simp [hall1 i]), add_zero] at hsum; exact hsum
        have hEA_empty : E_A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          obtain ⟨heE, hnoB⟩ := Finset.mem_filter.mp he
          obtain ⟨j, -, hj_card⟩ :=
            exists_comp_of_edge_disjoint_B hP (mem_edgeFinset.mp heE) hnoB
          have h1 := hall1 j; omega
        rw [hbs] at hEB_le; rw [hpart, hEA_empty, Finset.card_empty, add_zero]
        exact le_trans hEB_le (le_max_right _ _)
  · exact max_le (turanNumber_two_mul_add_one_le_exCliqueMatching (by omega) hn)
      (card_edgeFinset_extremalGraph_le_exCliqueMatching hk)

end MainTheorem

end Papers.arxiv_2302_04695
