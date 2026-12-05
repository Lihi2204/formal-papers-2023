module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Yuka Machino, Pedro
   Soto, "Near-Optimal Fault Tolerance for Efficient Batch Matrix Multiplication via an Additive
   Combinatorics Lens", arXiv:2312.16460, https://arxiv.org/abs/2312.16460. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Papers.arxiv_2312_16460.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Linear Lower Bound on the Recovery Threshold of Rook Codes

This file formalizes Section 3 (`sec:LB`, `main.tex:273-389`) and Theorems 1.1–1.2
(`thm:x`, `theorem:lower`, `main.tex:216-236`) of arXiv:2312.16460, proving that every Rook Code
for batch matrix multiplication has a super-linear recovery threshold `ω(n)`.

## Main definitions

* `Papers.arxiv_2312_16460.modHash`: The modular hash `φ_λ(x) = (λ * x) mod q ∈ {0, ..., q - 1}`
  (`main.tex:349-350`).

## Main results

* `Papers.arxiv_2312_16460.ruzsa_triangle_inequality`: Theorem 3.1 (`thm:ruzsa`,
  `main.tex:288-292`).
* `Papers.arxiv_2312_16460.pluennecke_ruzsa_inequality`: Theorem 3.2 (`thm:PR`,
  `main.tex:295-301`).
* `Papers.arxiv_2312_16460.card_sum_sub_le`: Lemma 3.3 (`lemma:size_bound`, `main.tex:305-328`),
  bounding `|P + Q - P - Q| ≤ K^7 * n`.
* `Papers.arxiv_2312_16460.triangle_removal_lemma` and
  `Papers.arxiv_2312_16460.triangle_removal_asymptotic`: Theorem 3.4
  (`theorem:triangleRemoval`, `main.tex:332-335`).
* `Papers.arxiv_2312_16460.modHash_linear_combination`: Property 2 (`property:sum`,
  `main.tex:353-356`).
* `Papers.arxiv_2312_16460.exists_good_subset_quad_bound`: Existence of `T' ⊆ Fin n` with
  `|T'| ≥ n / 4` satisfying Property 3 (`property:set`, `main.tex:369-374`).
* `Papers.arxiv_2312_16460.sumset_superlinear` and
  `Papers.arxiv_2312_16460.sumset_superlinear_zero_mem`: Theorem 1.2 (`theorem:lower`,
  `main.tex:226-229`).
* `Papers.arxiv_2312_16460.rookRecoveryThreshold_superlinear`: Theorem 1.1 (`thm:x`,
  `main.tex:216-220`), showing `Recovery_{Rook-Codes}(n) = ω(n)`.
-/

public section

open Asymptotics Filter Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Pointwise

namespace Papers.arxiv_2312_16460

/-! ### Additive combinatorics prerequisites (`thm:ruzsa`, `thm:PR`, `lemma:size_bound`) -/

private lemma card_sub_comm (A B : Finset ℤ) : (A - B).card = (B - A).card := by
  have h : -(A - B) = B - A := by
    ext z
    simp only [Finset.mem_neg', Finset.mem_sub]
    constructor
    · rintro ⟨a, ha, b, hb, hab⟩
      exact ⟨b, hb, a, ha, by linarith⟩
    · rintro ⟨b, hb, a, ha, hba⟩
      exact ⟨a, ha, b, hb, by linarith⟩
  rw [← h, Finset.card_neg]

/-- Theorem 3.1 (Ruzsa's Triangle Inequality, `thm:ruzsa`, `main.tex:288-292`): for finite sets
`A, B, C ⊆ ℤ`, `|A| * |B - C| ≤ |A - B| * |A - C|`. -/
theorem ruzsa_triangle_inequality (A B C : Finset ℤ) :
    A.card * (B - C).card ≤ (A - B).card * (A - C).card := by
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub B A C
  rw [mul_comm (B - C).card A.card, card_sub_comm B A, card_sub_comm C A] at h
  exact h

/-- Theorem 3.2 (The Plünnecke–Ruzsa Inequality, `thm:PR`, `main.tex:295-301`): if `A` is
nonempty and `|A + B| ≤ K * |A|`, then `|rB - ℓB| ≤ K^(r + ℓ) * |A|` for all `r, ℓ : ℕ`. -/
theorem pluennecke_ruzsa_inequality {A B : Finset ℤ} (hA : A.Nonempty) {K : ℝ}
    (hK : ((A + B).card : ℝ) ≤ K * A.card) (r ℓ : ℕ) :
    ((r • B - ℓ • B).card : ℝ) ≤ K ^ (r + ℓ) * A.card := by
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B r ℓ
  have hprR : ((r • B - ℓ • B).card : ℝ) ≤
      (((A + B).card : ℝ) / A.card) ^ (r + ℓ) * A.card := by
    have h1 := (NNRat.cast_le (K := ℝ)).mpr hpr
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using h1
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hdiv : ((A + B).card : ℝ) / A.card ≤ K := (div_le_iff₀ hApos).mpr hK
  have hnonneg : 0 ≤ ((A + B).card : ℝ) / A.card := by positivity
  calc
    ((r • B - ℓ • B).card : ℝ)
      ≤ (((A + B).card : ℝ) / A.card) ^ (r + ℓ) * A.card := hprR
    _ ≤ K ^ (r + ℓ) * A.card := by
      gcongr

private lemma sub_sub_sub_eq (P Q : Finset ℤ) :
    (P - P) - (Q - Q) = P + Q - P - Q := by
  ext z
  simp only [Finset.mem_sub, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, _, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, rfl⟩
    refine ⟨p₁ + q₂ - p₂, ⟨p₁ + q₂, ⟨p₁, hp₁, q₂, hq₂, rfl⟩, p₂, hp₂, rfl⟩, q₁, hq₁, ?_⟩
    ring
  · rintro ⟨_, ⟨_, ⟨p₁, hp₁, q₂, hq₂, rfl⟩, p₂, hp₂, rfl⟩, q₁, hq₁, rfl⟩
    refine ⟨p₁ - p₂, ⟨p₁, hp₁, p₂, hp₂, rfl⟩, q₁ - q₂, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, ?_⟩
    ring

private lemma sub_self_sub_eq_two_nsmul_sub (P : Finset ℤ) :
    P - (P - P) = 2 • P - 1 • P := by
  rw [two_nsmul, one_nsmul]
  ext z
  simp only [Finset.mem_sub, Finset.mem_add]
  constructor
  · rintro ⟨p₁, hp₁, _, ⟨p₂, hp₂, p₃, hp₃, rfl⟩, rfl⟩
    exact ⟨p₁ + p₃, ⟨p₁, hp₁, p₃, hp₃, rfl⟩, p₂, hp₂, by ring⟩
  · rintro ⟨_, ⟨p₁, hp₁, p₃, hp₃, rfl⟩, p₂, hp₂, rfl⟩
    exact ⟨p₁, hp₁, p₂ - p₃, ⟨p₂, hp₂, p₃, hp₃, rfl⟩, by ring⟩

private lemma sub_sub_eq_add_sub (P Q : Finset ℤ) :
    P - (Q - Q) = P + Q - Q := by
  ext z
  simp only [Finset.mem_sub, Finset.mem_add]
  constructor
  · rintro ⟨p, hp, _, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, rfl⟩
    exact ⟨p + q₂, ⟨p, hp, q₂, hq₂, rfl⟩, q₁, hq₁, by ring⟩
  · rintro ⟨_, ⟨p, hp, q₂, hq₂, rfl⟩, q₁, hq₁, rfl⟩
    exact ⟨p, hp, q₁ - q₂, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, by ring⟩

private lemma neg_sub_sub_card (P Q : Finset ℤ) :
    ((-P) - (Q - Q)).card = (P + Q - Q).card := by
  have h : -((-P) - (Q - Q)) = P + Q - Q := by
    ext z
    simp only [Finset.mem_neg', Finset.mem_sub, Finset.mem_add]
    constructor
    · rintro ⟨p, hp, _, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, hz⟩
      exact ⟨-p + q₁, ⟨-p, hp, q₁, hq₁, rfl⟩, q₂, hq₂, by linarith⟩
    · rintro ⟨_, ⟨p, hp, q₁, hq₁, rfl⟩, q₂, hq₂, rfl⟩
      exact ⟨-p, by simpa using hp, q₁ - q₂, ⟨q₁, hq₁, q₂, hq₂, rfl⟩, by ring⟩
  rw [← h, Finset.card_neg]

private lemma sub_neg_eq_add_comm (P Q : Finset ℤ) : Q - (-P) = P + Q := by
  ext z
  simp only [Finset.mem_sub, Finset.mem_neg', Finset.mem_add]
  constructor
  · rintro ⟨q, hq, p, hp, rfl⟩
    exact ⟨-p, hp, q, hq, by ring⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨q, hq, -p, by simpa using hp, by ring⟩

/-- Lemma 3.3 (`lemma:size_bound`, `main.tex:305-328`): if `|P| = |Q| = n` and `|P + Q| ≤ K * n`,
then `|P + Q - P - Q| ≤ K^7 * n`. -/
theorem card_sum_sub_le {P Q : Finset ℤ} {n : ℕ} {K : ℝ}
    (hP : P.card = n) (hQ : Q.card = n) (hPQ : ((P + Q).card : ℝ) ≤ K * n) :
    ((P + Q - P - Q).card : ℝ) ≤ K ^ 7 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hPe : P = ∅ := Finset.card_eq_zero.mp hP
    have hQe : Q = ∅ := Finset.card_eq_zero.mp hQ
    simp [hPe, hQe]
  · have hPne : P.Nonempty := Finset.card_pos.mp (hP ▸ hn)
    have hQne : Q.Nonempty := Finset.card_pos.mp (hQ ▸ hn)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hKnonneg : 0 ≤ K := by
      have h0 : (0 : ℝ) ≤ K * n := le_trans (Nat.cast_nonneg _) hPQ
      exact nonneg_of_mul_nonneg_left h0 hnR
    -- Step 1: Ruzsa triangle inequality on (P, P - P, Q - Q).
    have hR1 : (n : ℝ) * ((P + Q - P - Q).card : ℝ) ≤
        ((2 • P - 1 • P).card : ℝ) * ((P + Q - Q).card : ℝ) := by
      have h := ruzsa_triangle_inequality P (P - P) (Q - Q)
      rw [hP, sub_sub_sub_eq, sub_self_sub_eq_two_nsmul_sub, sub_sub_eq_add_sub] at h
      exact_mod_cast h
    -- Step 2: Plünnecke–Ruzsa on (Q, P) and (P, Q) with r = 2, ℓ = 1.
    have hQP : ((Q + P).card : ℝ) ≤ K * Q.card := by
      rw [add_comm Q P, hQ]; exact hPQ
    have hP3 : ((2 • P - 1 • P).card : ℝ) ≤ K ^ 3 * n := by
      simpa [hQ] using pluennecke_ruzsa_inequality hQne hQP 2 1
    have hQ3 : ((2 • Q - 1 • Q).card : ℝ) ≤ K ^ 3 * n := by
      have hPQ' : ((P + Q).card : ℝ) ≤ K * P.card := by rw [hP]; exact hPQ
      simpa [hP] using pluennecke_ruzsa_inequality hPne hPQ' 2 1
    -- Step 3: Ruzsa triangle inequality on (Q, -P, Q - Q).
    have hR2 : (n : ℝ) * ((P + Q - Q).card : ℝ) ≤
        ((P + Q).card : ℝ) * ((2 • Q - 1 • Q).card : ℝ) := by
      have h := ruzsa_triangle_inequality Q (-P) (Q - Q)
      rw [hQ, neg_sub_sub_card, sub_neg_eq_add_comm, sub_self_sub_eq_two_nsmul_sub] at h
      exact_mod_cast h
    have hPQQ : ((P + Q - Q).card : ℝ) ≤ K ^ 4 * n := by
      have hmul : (n : ℝ) * ((P + Q - Q).card : ℝ) ≤ (n : ℝ) * (K ^ 4 * n) := by
        calc
          (n : ℝ) * ((P + Q - Q).card : ℝ)
            ≤ ((P + Q).card : ℝ) * ((2 • Q - 1 • Q).card : ℝ) := hR2
          _ ≤ (K * n) * (K ^ 3 * n) := by gcongr
          _ = (n : ℝ) * (K ^ 4 * n) := by ring
      exact le_of_mul_le_mul_left hmul hnR
    -- Step 4: Combine Step 1, Step 2, and Step 3.
    have hfinal : (n : ℝ) * ((P + Q - P - Q).card : ℝ) ≤ (n : ℝ) * (K ^ 7 * n) := by
      calc
        (n : ℝ) * ((P + Q - P - Q).card : ℝ)
          ≤ ((2 • P - 1 • P).card : ℝ) * ((P + Q - Q).card : ℝ) := hR1
        _ ≤ (K ^ 3 * n) * (K ^ 4 * n) := by gcongr
        _ = (n : ℝ) * (K ^ 7 * n) := by ring
    exact le_of_mul_le_mul_left hfinal hnR

/-! ### Triangle Removal Lemma (`theorem:triangleRemoval`, `main.tex:332-335`) -/

/-- Theorem 3.4 (Triangle Removal Lemma, quantitative form, `theorem:triangleRemoval`,
`main.tex:332-335`): for every `ε > 0`, there exists `δ > 0` such that any finite graph with
fewer than `δ * |V|^3` triangles can be made triangle-free by deleting fewer than `ε * |V|^2`
edges. -/
theorem triangle_removal_lemma {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      ((G.cliqueFinset 3).card : ℝ) < δ * (Fintype.card α : ℝ) ^ 3 →
      ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
        ((G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ)) <
          ε * (Fintype.card α : ℝ) ^ 2 ∧ G'.CliqueFree 3 := by
  refine ⟨SimpleGraph.triangleRemovalBound ε, SimpleGraph.triangleRemovalBound_pos hε, ?_⟩
  intro α _ _ G _ htri
  obtain ⟨G', hle, inst, hedge, hfree⟩ := SimpleGraph.triangle_removal htri
  exact ⟨G', hle, inst, by simpa [Nat.cast_pow] using hedge, hfree⟩

/-- Theorem 3.4 (Triangle Removal Lemma, asymptotic `o(|V|^3) → o(|V|^2)` form,
`theorem:triangleRemoval`, `main.tex:332-335`). -/
theorem triangle_removal_asymptotic {V : ℕ → ℕ}
    (G : ∀ k, SimpleGraph (Fin (V k))) [∀ k, DecidableRel (G k).Adj]
    (htri : (fun k ↦ (((G k).cliqueFinset 3).card : ℝ)) =o[atTop]
      (fun k ↦ ((V k : ℝ) ^ 3))) :
    ∃ (G' : ∀ k, SimpleGraph (Fin (V k))) (_ : ∀ k, DecidableRel (G' k).Adj),
      (∀ k, G' k ≤ G k) ∧ (∀ k, (G' k).CliqueFree 3) ∧
      (fun k ↦ (((G k).edgeFinset.card : ℝ) - ((G' k).edgeFinset.card : ℝ))) =o[atTop]
        (fun k ↦ ((V k : ℝ) ^ 2)) := by
  classical
  have hex : ∀ k, ∃ G' ≤ G k, G'.CliqueFree 3 ∧
      ∀ H ≤ G k, H.CliqueFree 3 →
        (G k).edgeFinset.card - G'.edgeFinset.card ≤
          (G k).edgeFinset.card - H.edgeFinset.card := by
    intro k
    let S : Set ℕ := { d : ℕ | ∃ H ≤ G k, H.CliqueFree 3 ∧
      (G k).edgeFinset.card - H.edgeFinset.card = d }
    have hSne : S.Nonempty := ⟨(G k).edgeFinset.card, ⊥, bot_le,
      SimpleGraph.cliqueFree_bot (by decide), by
        convert Nat.sub_zero (G k).edgeFinset.card using 2
        exact Finset.card_eq_zero.mpr (by ext e; simp)⟩
    obtain ⟨G', hle, hfree, hd⟩ := Nat.sInf_mem hSne
    refine ⟨G', hle, hfree, fun H hHle hHfree ↦ ?_⟩
    rw [hd]
    exact Nat.sInf_le ⟨H, hHle, hHfree, rfl⟩
  choose G' hle hfree hmin using hex
  refine ⟨G', fun _ ↦ inferInstance, hle, hfree, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδpos, htr⟩ := triangle_removal_lemma hc
  have hev := (Asymptotics.isLittleO_iff.mp htri) (half_pos hδpos)
  filter_upwards [hev] with k hk
  have hVnonneg : (0 : ℝ) ≤ (V k : ℝ) ^ 2 := by positivity
  have hle_edges : (G' k).edgeFinset.card ≤ (G k).edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono (hle k))
  have hdiff_nonneg : (0 : ℝ) ≤ ((G k).edgeFinset.card : ℝ) - ((G' k).edgeFinset.card : ℝ) := by
    have : ((G' k).edgeFinset.card : ℝ) ≤ ((G k).edgeFinset.card : ℝ) := Nat.cast_le.mpr hle_edges
    linarith
  rw [Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg hVnonneg]
  rcases Nat.eq_zero_or_pos (V k) with hV0 | hVpos
  · have : IsEmpty (Fin (V k)) := by rw [hV0]; infer_instance
    have hG0 : (G k).edgeFinset.card = 0 := by
      simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    have hG'0 : (G' k).edgeFinset.card = 0 := by
      simp [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp [hG0, hG'0, hV0]
  · have hlt : (((G k).cliqueFinset 3).card : ℝ) < δ * (Fintype.card (Fin (V k)) : ℝ) ^ 3 := by
      rw [Fintype.card_fin]
      have h1 : ‖(((G k).cliqueFinset 3).card : ℝ)‖ ≤ (δ / 2) * ‖((V k : ℝ) ^ 3)‖ := hk
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at h1
      have hV3pos : (0 : ℝ) < (V k : ℝ) ^ 3 := by positivity
      nlinarith
    obtain ⟨H, hHle, instH, hHedge, hHfree⟩ := htr (G k) hlt
    have hnat : (G k).edgeFinset.card - (G' k).edgeFinset.card ≤
        (G k).edgeFinset.card -
          (@SimpleGraph.edgeFinset _ H (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card := by
      have hcard_eq : (@SimpleGraph.edgeFinset _ H
          (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card =
          (@SimpleGraph.edgeFinset _ H
            (@SimpleGraph.fintypeEdgeSet _ H _
              (fun a b ↦ Classical.propDecidable (H.Adj a b)))).card := by
        congr 1
        ext e
        simp [SimpleGraph.mem_edgeFinset]
      rw [hcard_eq]
      exact hmin k H hHle hHfree
    have hHle_card :
        (@SimpleGraph.edgeFinset _ H (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card ≤
          (G k).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hHle)
    have hcast : ((G k).edgeFinset.card : ℝ) - ((G' k).edgeFinset.card : ℝ) ≤
        ((G k).edgeFinset.card : ℝ) -
          ((@SimpleGraph.edgeFinset _ H (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card : ℝ) := by
      have h1 : (((G k).edgeFinset.card - (G' k).edgeFinset.card : ℕ) : ℝ) ≤
          (((G k).edgeFinset.card -
            (@SimpleGraph.edgeFinset _ H
              (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rwa [Nat.cast_sub hle_edges, Nat.cast_sub hHle_card] at h1
    have hHedge' : ((G k).edgeFinset.card : ℝ) -
        ((@SimpleGraph.edgeFinset _ H (@SimpleGraph.fintypeEdgeSet _ H _ instH)).card : ℝ) <
        c * (V k : ℝ) ^ 2 := by
      simpa [Fintype.card_fin] using hHedge
    exact hcast.trans hHedge'.le

/-! ### Modular hash `φ_λ`, Properties 2 & 3, and tripartite graph (`main.tex:347-389`) -/

/-- Modular hash `φ_λ(x) = (λ * x) mod q ∈ {0, ..., q - 1}` (`main.tex:349-350`). -/
def modHash (q : ℕ) (lam : ℕ) (x : ℤ) : ℤ :=
  ((lam : ℤ) * x) % (q : ℤ)

/-- `modHash q lam x` is non-negative when `q > 0`. -/
theorem modHash_nonneg {q : ℕ} (hq : 0 < q) (lam : ℕ) (x : ℤ) :
    0 ≤ modHash q lam x :=
  Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hq.ne')

/-- `modHash q lam x` is strictly less than `q` when `q > 0`. -/
theorem modHash_lt {q : ℕ} (hq : 0 < q) (lam : ℕ) (x : ℤ) :
    modHash q lam x < (q : ℤ) :=
  Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hq)

/-- Property 2 (`property:sum`, `main.tex:353-356`): if `0 ≤ ∑ a_i φ_λ(x_i) < q`, then
`∑ a_i φ_λ(x_i) = φ_λ(∑ a_i x_i)`. -/
theorem modHash_linear_combination {ι : Type*} (s : Finset ι) (q : ℕ)
    (lam : ℕ) (a x : ι → ℤ)
    (h0 : 0 ≤ ∑ i ∈ s, a i * modHash q lam (x i))
    (hlt : ∑ i ∈ s, a i * modHash q lam (x i) < (q : ℤ)) :
    ∑ i ∈ s, a i * modHash q lam (x i) = modHash q lam (∑ i ∈ s, a i * x i) := by
  have hZ : ((∑ i ∈ s, a i * modHash q lam (x i) : ℤ) : ZMod q) =
      (((lam : ℤ) * (∑ i ∈ s, a i * x i) : ℤ) : ZMod q) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((modHash q lam (x i) : ℤ) : ZMod q) = (((lam : ℤ) * x i : ℤ) : ZMod q) :=
      (ZMod.intCast_eq_intCast_iff _ _ q).mpr (Int.mod_modEq _ _)
    rw [hi]
    push_cast
    ring
  have hcong : (∑ i ∈ s, a i * modHash q lam (x i)) ≡
      (lam : ℤ) * (∑ i ∈ s, a i * x i) [ZMOD (q : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ q).mp hZ
  have hmod : (∑ i ∈ s, a i * modHash q lam (x i)) % (q : ℤ) =
      modHash q lam (∑ i ∈ s, a i * x i) := hcong
  rw [← hmod, Int.emod_eq_of_lt h0 hlt]

private lemma dvd_toNat_of_int_dvd {N : ℕ} (hNpos : 0 < N) {y : ℤ}
    (hy0 : 0 ≤ y) (hdvd : (N : ℤ) ∣ y) : N ∣ y.toNat := by
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ hy0) (Nat.cast_pos.mpr hNpos)
  refine ⟨k.toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hk0]
  exact hk

private lemma exists_good_lam {D : Finset ℤ} (h0 : (0 : ℤ) ∈ D) {q : ℕ}
    (hq : q.Prime) (hq_odd : 2 < q) (hq_gt : ∀ x ∈ D, |x| < (q : ℤ)) :
    ∃ lam ∈ Finset.Ico 1 q, ∀ x ∈ D, ((D.card : ℤ) ∣ modHash q lam x) → x = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqpos : 0 < q := hq.pos
  set N : ℕ := D.card
  have hNpos : 0 < N := Finset.card_pos.mpr ⟨0, h0⟩
  have hbad_le : ∀ x ∈ D.erase 0,
      ((Finset.Ico 1 q).filter fun lam ↦ (N : ℤ) ∣ modHash q lam x).card ≤ (q - 1) / N := by
    intro x hx
    have hxD : x ∈ D := Finset.mem_of_mem_erase hx
    have hxne : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hxq : ¬ ((q : ℤ) ∣ x) := by
      intro hdvd
      obtain ⟨m, rfl⟩ := hdvd
      have hmne : m ≠ 0 := right_ne_zero_of_mul hxne
      have hm1 : 1 ≤ |m| := Int.one_le_abs hmne
      have hq0 : (0 : ℤ) ≤ q := Nat.cast_nonneg q
      have habs : |(q : ℤ) * m| = (q : ℤ) * |m| := by rw [abs_mul, abs_of_nonneg hq0]
      have hlt := hq_gt ((q : ℤ) * m) hxD
      rw [habs] at hlt
      nlinarith
    have hxZ : (x : ZMod q) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let f : ℕ → ℕ := fun lam ↦ (modHash q lam x).toNat / N
    have hmaps : ∀ lam ∈ (Finset.Ico 1 q).filter (fun lam ↦ (N : ℤ) ∣ modHash q lam x),
        f lam ∈ Finset.Icc 1 ((q - 1) / N) := by
      intro lam hlam
      rw [Finset.mem_filter, Finset.mem_Ico] at hlam
      obtain ⟨⟨hlam1, hlamq⟩, hdvd⟩ := hlam
      have hlamZ : (lam : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hprodZ : (((lam : ℤ) * x : ℤ) : ZMod q) ≠ 0 := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact mul_ne_zero hlamZ hxZ
      have hhash_ne : modHash q lam x ≠ 0 := by
        intro hz
        apply hprodZ
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_of_emod_eq_zero hz
      have hhash_nonneg : 0 ≤ modHash q lam x := modHash_nonneg hqpos lam x
      have hhash_pos : 0 < modHash q lam x := lt_of_le_of_ne hhash_nonneg hhash_ne.symm
      have hhash_lt : modHash q lam x < (q : ℤ) := modHash_lt hqpos lam x
      have hnat_pos : 0 < (modHash q lam x).toNat := by omega
      have hnat_le : (modHash q lam x).toNat ≤ q - 1 := by omega
      have hNdvd : N ∣ (modHash q lam x).toNat := dvd_toNat_of_int_dvd hNpos hhash_nonneg hdvd
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hnat_le⟩
      have hNle : N ≤ (modHash q lam x).toNat := Nat.le_of_dvd hnat_pos hNdvd
      exact (Nat.one_le_div_iff hNpos).mpr hNle
    have hinj : Set.InjOn f
        ((Finset.Ico 1 q).filter (fun lam ↦ (N : ℤ) ∣ modHash q lam x) : Set ℕ) := by
      intro lam₁ h₁ lam₂ h₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
      have h1_nonneg : 0 ≤ modHash q lam₁ x := modHash_nonneg hqpos lam₁ x
      have h2_nonneg : 0 ≤ modHash q lam₂ x := modHash_nonneg hqpos lam₂ x
      have hmod1 : (modHash q lam₁ x).toNat % N = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_toNat_of_int_dvd hNpos h1_nonneg h₁.2)
      have hmod2 : (modHash q lam₂ x).toNat % N = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_toNat_of_int_dvd hNpos h2_nonneg h₂.2)
      have htoNat : (modHash q lam₁ x).toNat = (modHash q lam₂ x).toNat := by
        have e1 := Nat.div_add_mod (modHash q lam₁ x).toNat N
        have e2 := Nat.div_add_mod (modHash q lam₂ x).toNat N
        rw [hmod1, add_zero] at e1
        rw [hmod2, add_zero] at e2
        dsimp [f] at hfeq
        rw [← e1, ← e2, hfeq]
      have hhash_eq : modHash q lam₁ x = modHash q lam₂ x := by
        rw [← Int.toNat_of_nonneg h1_nonneg, ← Int.toNat_of_nonneg h2_nonneg, htoNat]
      have hcong : ((lam₁ : ℤ) * x) ≡ ((lam₂ : ℤ) * x) [ZMOD (q : ℤ)] :=
        (Int.mod_modEq _ _).symm.trans (by
          change modHash q lam₁ x ≡ (lam₂ : ℤ) * x [ZMOD (q : ℤ)]
          rw [hhash_eq]
          exact Int.mod_modEq _ _)
      have hZ : (((lam₁ : ℤ) * x : ℤ) : ZMod q) = (((lam₂ : ℤ) * x : ℤ) : ZMod q) :=
        (ZMod.intCast_eq_intCast_iff _ _ q).mpr hcong
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hZ
      have hlamZ : (lam₁ : ZMod q) = (lam₂ : ZMod q) := mul_right_cancel₀ hxZ hZ
      have hval := congrArg ZMod.val hlamZ
      rw [ZMod.val_natCast_of_lt h₁.1.2, ZMod.val_natCast_of_lt h₂.1.2] at hval
      exact hval
    calc
      ((Finset.Ico 1 q).filter fun lam ↦ (N : ℤ) ∣ modHash q lam x).card
        ≤ (Finset.Icc 1 ((q - 1) / N)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ = (q - 1) / N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  let bad : Finset ℕ :=
    (D.erase 0).biUnion fun x ↦
      (Finset.Ico 1 q).filter fun lam ↦ (N : ℤ) ∣ modHash q lam x
  have hbad_lt : bad.card < (Finset.Ico 1 q).card := by
    have hcard_erase : (D.erase 0).card = N - 1 := Finset.card_erase_of_mem h0
    have hle1 : bad.card ≤ (N - 1) * ((q - 1) / N) := by
      calc
        bad.card ≤ ∑ x ∈ D.erase 0,
            ((Finset.Ico 1 q).filter fun lam ↦ (N : ℤ) ∣ modHash q lam x).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ D.erase 0, ((q - 1) / N) := Finset.sum_le_sum hbad_le
        _ = (N - 1) * ((q - 1) / N) := by rw [Finset.sum_const, smul_eq_mul, hcard_erase]
    have hmul : N * ((q - 1) / N) ≤ q - 1 := Nat.mul_div_le (q - 1) N
    rw [Nat.card_Ico]
    rcases Nat.eq_zero_or_pos ((q - 1) / N) with h0q | hposq
    · rw [h0q, mul_zero] at hle1; omega
    · have hlt : (N - 1) * ((q - 1) / N) < N * ((q - 1) / N) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hposq
      omega
  have hdiff : ((Finset.Ico 1 q) \ bad).Nonempty :=
    Finset.card_pos.mp (by
      have hsub : bad ⊆ Finset.Ico 1 q := by
        intro lam hlam
        rw [Finset.mem_biUnion] at hlam
        obtain ⟨_, _, hl⟩ := hlam
        exact (Finset.mem_filter.mp hl).1
      rw [Finset.card_sdiff_of_subset hsub]
      omega)
  obtain ⟨lam, hlam⟩ := hdiff
  rw [Finset.mem_sdiff] at hlam
  refine ⟨lam, hlam.1, fun x hxD hdvd ↦ ?_⟩
  by_contra hxne
  apply hlam.2
  rw [Finset.mem_biUnion]
  exact ⟨x, Finset.mem_erase.mpr ⟨hxne, hxD⟩, Finset.mem_filter.mpr ⟨hlam.1, hdvd⟩⟩

/-- Property 3 (`property:set`, `main.tex:369-374`): for any odd prime `q`, `lam`, and
`p, q_seq : Fin n → ℤ`, there exists `T' ⊆ Finset.univ` with `4 * T'.card ≥ n` such that
`|φ_λ(p_k) - φ_λ(p_i) + φ_λ(q_k) - φ_λ(q_j)| < q` (and in particular `≤ q`) for all
`i, j, k ∈ T'`. -/
theorem exists_good_subset_quad_bound {n q : ℕ} (hq : q.Prime) (hq_odd : 2 < q) (lam : ℕ)
    (p q_seq : Fin n → ℤ) :
    ∃ T' : Finset (Fin n), n ≤ 4 * T'.card ∧
      ∀ i ∈ T', ∀ j ∈ T', ∀ k ∈ T',
        |modHash q lam (p k) - modHash q lam (p i) +
          modHash q lam (q_seq k) - modHash q lam (q_seq j)| < (q : ℤ) := by
  have hqpos : 0 < q := hq.pos
  have hq2 : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    exact hq.eq_two_or_odd.resolve_left hne2
  set h : ℤ := (((q - 1) / 2 : ℕ) : ℤ)
  have h2h : 2 * h = (q : ℤ) - 1 := by omega
  let T₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ modHash q lam (p k) ≤ h
  let T₂ : Finset (Fin n) := Finset.univ.filter fun k ↦ h < modHash q lam (p k)
  have hTsum : T₁.card + T₂.card = n := by
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hunion : T₁ ∪ T₂ = Finset.univ := by
      ext k
      simp only [T₁, T₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt (modHash q lam (p k)) h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hT_exists : ∃ T : Finset (Fin n), n ≤ 2 * T.card ∧
      ∀ i ∈ T, ∀ k ∈ T, |modHash q lam (p k) - modHash q lam (p i)| ≤ h := by
    rcases le_total T₂.card T₁.card with hle | hle
    · refine ⟨T₁, by omega, fun i hi k hk ↦ ?_⟩
      have hi1 : modHash q lam (p i) ≤ h := (Finset.mem_filter.mp hi).2
      have hk1 : modHash q lam (p k) ≤ h := (Finset.mem_filter.mp hk).2
      have hi0 : 0 ≤ modHash q lam (p i) := modHash_nonneg hqpos lam (p i)
      have hk0 : 0 ≤ modHash q lam (p k) := modHash_nonneg hqpos lam (p k)
      rw [abs_le]; constructor <;> omega
    · refine ⟨T₂, by omega, fun i hi k hk ↦ ?_⟩
      have hi1 : h < modHash q lam (p i) := (Finset.mem_filter.mp hi).2
      have hk1 : h < modHash q lam (p k) := (Finset.mem_filter.mp hk).2
      have hiq : modHash q lam (p i) < (q : ℤ) := modHash_lt hqpos lam (p i)
      have hkq : modHash q lam (p k) < (q : ℤ) := modHash_lt hqpos lam (p k)
      rw [abs_le]; constructor <;> omega
  obtain ⟨T, hTcard, hTdiff⟩ := hT_exists
  let U₁ : Finset (Fin n) := T.filter fun k ↦ modHash q lam (q_seq k) ≤ h
  let U₂ : Finset (Fin n) := T.filter fun k ↦ h < modHash q lam (q_seq k)
  have hUsum : U₁.card + U₂.card = T.card := by
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hunion : U₁ ∪ U₂ = T := by
      ext k; simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
      · intro hk; rcases le_or_gt (modHash q lam (q_seq k)) h with hle | hgt
        · exact Or.inl ⟨hk, hle⟩
        · exact Or.inr ⟨hk, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU_exists : ∃ T' : Finset (Fin n), T' ⊆ T ∧ T.card ≤ 2 * T'.card ∧
      ∀ j ∈ T', ∀ k ∈ T', |modHash q lam (q_seq k) - modHash q lam (q_seq j)| ≤ h := by
    rcases le_total U₂.card U₁.card with hle | hle
    · refine ⟨U₁, Finset.filter_subset _ _, by omega, fun j hj k hk ↦ ?_⟩
      have hj1 : modHash q lam (q_seq j) ≤ h := (Finset.mem_filter.mp hj).2
      have hk1 : modHash q lam (q_seq k) ≤ h := (Finset.mem_filter.mp hk).2
      have hj0 : 0 ≤ modHash q lam (q_seq j) := modHash_nonneg hqpos lam (q_seq j)
      have hk0 : 0 ≤ modHash q lam (q_seq k) := modHash_nonneg hqpos lam (q_seq k)
      rw [abs_le]; constructor <;> omega
    · refine ⟨U₂, Finset.filter_subset _ _, by omega, fun j hj k hk ↦ ?_⟩
      have hj1 : h < modHash q lam (q_seq j) := (Finset.mem_filter.mp hj).2
      have hk1 : h < modHash q lam (q_seq k) := (Finset.mem_filter.mp hk).2
      have hjq : modHash q lam (q_seq j) < (q : ℤ) := modHash_lt hqpos lam (q_seq j)
      have hkq : modHash q lam (q_seq k) < (q : ℤ) := modHash_lt hqpos lam (q_seq k)
      rw [abs_le]; constructor <;> omega
  obtain ⟨T', hT'sub, hT'card, hT'diff⟩ := hU_exists
  refine ⟨T', by omega, fun i hi j hj k hk ↦ ?_⟩
  have hp_bd := hTdiff i (hT'sub hi) k (hT'sub hk)
  have hq_bd := hT'diff j hj k hk
  have htri : |modHash q lam (p k) - modHash q lam (p i) +
      modHash q lam (q_seq k) - modHash q lam (q_seq j)| ≤
      |modHash q lam (p k) - modHash q lam (p i)| +
      |modHash q lam (q_seq k) - modHash q lam (q_seq j)| := by
    have heq : modHash q lam (p k) - modHash q lam (p i) +
        modHash q lam (q_seq k) - modHash q lam (q_seq j) =
        (modHash q lam (p k) - modHash q lam (p i)) +
        (modHash q lam (q_seq k) - modHash q lam (q_seq j)) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith

private lemma modHash_four_term_eq (q : ℕ) (lam : ℕ) (a b c d : ℤ)
    (h0 : 0 ≤ modHash q lam a + modHash q lam b - modHash q lam c - modHash q lam d)
    (hlt : modHash q lam a + modHash q lam b - modHash q lam c - modHash q lam d < (q : ℤ)) :
    modHash q lam a + modHash q lam b - modHash q lam c - modHash q lam d =
      modHash q lam (a + b - c - d) := by
  let coeff : Fin 4 → ℤ := ![1, 1, -1, -1]
  let vals : Fin 4 → ℤ := ![a, b, c, d]
  have hsum1 : ∑ r : Fin 4, coeff r * modHash q lam (vals r) =
      modHash q lam a + modHash q lam b - modHash q lam c - modHash q lam d := by
    simp [Fin.sum_univ_four, coeff, vals]
    ring
  have hsum2 : ∑ r : Fin 4, coeff r * vals r = a + b - c - d := by
    simp [Fin.sum_univ_four, coeff, vals]
    ring
  rw [← hsum1, ← hsum2]
  exact modHash_linear_combination Finset.univ q lam coeff vals (by rwa [hsum1]) (by rwa [hsum1])

private lemma tripartite_removal_bound {n N : ℕ} [NeZero N] {K : ℝ}
    (hK : 1 ≤ K) (hn_le_N : n ≤ N) (hN_le : (N : ℝ) ≤ K ^ 7 * n)
    (T' : Finset (Fin n)) (hT'card : n ≤ 4 * T'.card)
    (u v : Fin n → ZMod N)
    (huniq : ∀ i ∈ T', ∀ j ∈ T', ∀ k ∈ T', u k + v k = u i + v j → i = k ∧ j = k) :
    27 * SimpleGraph.triangleRemovalBound (1 / (36 * K ^ 7)) * (n : ℝ) ≤ 1 := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hu_inj : ∀ i ∈ T', ∀ i' ∈ T', u i = u i' → i = i' := fun i hi i' hi' h ↦
    (huniq i hi i' hi' i' hi' (by rw [h])).1
  have hv_inj : ∀ i ∈ T', ∀ i' ∈ T', v i = v i' → i = i' := fun i hi i' hi' h ↦
    (huniq i' hi' i hi i' hi' (by rw [h])).2
  have huv_inj : ∀ i ∈ T', ∀ i' ∈ T', u i + v i = u i' + v i' → i = i' :=
    fun i hi i' hi' h ↦ (huniq i hi i hi i' hi' h.symm).1
  let tri : Finset (ZMod N × ZMod N × ZMod N) :=
    (Finset.univ ×ˢ T').image fun xi ↦ (xi.1, xi.1 + u xi.2, xi.1 + u xi.2 + v xi.2)
  have hmem_tri : ∀ (a b c : ZMod N), (a, b, c) ∈ tri ↔
      ∃ i ∈ T', b = a + u i ∧ c = a + u i + v i := by
    intro a b c
    simp only [tri, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists,
      Prod.mk.injEq]
    constructor
    · rintro ⟨x, i, hi, rfl, rfl, rfl⟩
      exact ⟨i, hi, rfl, rfl⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨a, i, hi, rfl, rfl, rfl⟩
  have hcard_tri : tri.card = N * T'.card := by
    have hinj : Set.InjOn
        (fun xi : ZMod N × Fin n ↦ (xi.1, xi.1 + u xi.2, xi.1 + u xi.2 + v xi.2))
        ((Finset.univ ×ˢ T' : Finset (ZMod N × Fin n)) : Set (ZMod N × Fin n)) := by
      rintro ⟨x₁, i₁⟩ h₁ ⟨x₂, i₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hb, -⟩ := heq
      exact Prod.ext rfl (hu_inj i₁ h₁.2 i₂ h₂.2 (add_left_cancel hb))
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, ZMod.card]
  have hDisj : ExplicitDisjoint tri :=
    { inj₀ := by
        intro a b c a' habc ha'bc
        rw [hmem_tri] at habc ha'bc
        obtain ⟨i, hi, hb1, hc1⟩ := habc
        obtain ⟨i', hi', hb2, hc2⟩ := ha'bc
        have hveq : v i = v i' := by linear_combination hc1.symm + hc2 + hb1 - hb2
        obtain rfl := hv_inj i hi i' hi' hveq
        linear_combination hb2 - hb1
      inj₁ := by
        intro a b c b' habc hab'c
        rw [hmem_tri] at habc hab'c
        obtain ⟨i, hi, hb1, hc1⟩ := habc
        obtain ⟨i', hi', hb2, hc2⟩ := hab'c
        have huveq : u i + v i = u i' + v i' := by linear_combination hc1.symm + hc2
        obtain rfl := huv_inj i hi i' hi' huveq
        rw [hb1, hb2]
      inj₂ := by
        intro a b c c' habc habc'
        rw [hmem_tri] at habc habc'
        obtain ⟨i, hi, hb1, hc1⟩ := habc
        obtain ⟨i', hi', hb2, hc2⟩ := habc'
        have hueq : u i = u i' := by linear_combination hb1.symm + hb2
        obtain rfl := hu_inj i hi i' hi' hueq
        rw [hc1, hc2] }
  have hNoAcc : NoAccidental tri :=
    { eq_or_eq_or_eq := by
        intro a a' b b' c c' ha' hb' hc'
        rw [hmem_tri] at ha' hb' hc'
        obtain ⟨j, hj, hb_a', hc_a'⟩ := ha'
        obtain ⟨k, hk, hb'_a, hc_a⟩ := hb'
        obtain ⟨i, hi, hb_a, hc'_a⟩ := hc'
        have hsum : u k + v k = u i + v j := by
          linear_combination hc_a.symm + hc_a' - hb_a' + hb_a
        obtain ⟨rfl, rfl⟩ := huniq i hi j hj k hk hsum
        exact Or.inr (Or.inl (by rw [hb_a, hb'_a])) }
  set ε : ℝ := 1 / (36 * K ^ 7)
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le zero_lt_one hK
  have hεpos : 0 < ε := by positivity
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hfar_ineq :
      ε * ((Fintype.card (ZMod N) + Fintype.card (ZMod N) + Fintype.card (ZMod N)) ^ 2 : ℕ) ≤
        (tri.card : ℝ) := by
    rw [ZMod.card, hcard_tri]
    push_cast
    have hT'R : (n : ℝ) ≤ 4 * (T'.card : ℝ) := by exact_mod_cast hT'card
    have h1 : ε * (3 * (N : ℝ)) ^ 2 = (N : ℝ) ^ 2 / (4 * K ^ 7) := by
      dsimp [ε]; field_simp; ring
    have h2 : (N : ℝ) ^ 2 / (4 * K ^ 7) ≤ (N : ℝ) * (T'.card : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ 7)]
      calc
        (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq (N : ℝ)
        _ ≤ (N : ℝ) * (K ^ 7 * (n : ℝ)) := by gcongr
        _ ≤ (N : ℝ) * (K ^ 7 * (4 * (T'.card : ℝ))) := by gcongr
        _ = (N : ℝ) * (T'.card : ℝ) * (4 * K ^ 7) := by ring
    have h3 : (((N : ℝ) + N + N) ^ 2) = (3 * (N : ℝ)) ^ 2 := by ring
    rw [h3, h1]
    exact h2
  have hfar : (TripartiteFromTriangles.graph tri).FarFromTriangleFree ε :=
    TripartiteFromTriangles.farFromTriangleFree tri hfar_ineq
  have hrem := hfar.le_card_cliqueFinset
  rw [TripartiteFromTriangles.card_triangles, hcard_tri] at hrem
  have hcardV : (Fintype.card (ZMod N ⊕ ZMod N ⊕ ZMod N) : ℝ) = 3 * (N : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_sum, ZMod.card]
    push_cast
    ring
  rw [hcardV] at hrem
  have hT'le : (T'.card : ℝ) ≤ (N : ℝ) := by
    have h1 : T'.card ≤ n := by simpa using Finset.card_le_univ T'
    exact_mod_cast h1.trans hn_le_N
  have hboundN : 27 * SimpleGraph.triangleRemovalBound ε * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 2 := by
    calc
      27 * SimpleGraph.triangleRemovalBound ε * (N : ℝ) ^ 3
        = SimpleGraph.triangleRemovalBound ε * (3 * (N : ℝ)) ^ 3 := by ring
      _ ≤ ((N * T'.card : ℕ) : ℝ) := hrem
      _ = (N : ℝ) * (T'.card : ℝ) := by push_cast; rfl
      _ ≤ (N : ℝ) * (N : ℝ) := by gcongr
      _ = (N : ℝ) ^ 2 := by ring
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hboundN1 : 27 * SimpleGraph.triangleRemovalBound ε * (N : ℝ) ≤ 1 := by
    have h1 : (27 * SimpleGraph.triangleRemovalBound ε * (N : ℝ)) * (N : ℝ) ^ 2 ≤
        1 * (N : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h1 hN2pos
  have htr_nonneg : 0 ≤ SimpleGraph.triangleRemovalBound ε :=
    (SimpleGraph.triangleRemovalBound_pos hεpos).le
  have hnR_le : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le_N
  calc
    27 * SimpleGraph.triangleRemovalBound ε * (n : ℝ)
      ≤ 27 * SimpleGraph.triangleRemovalBound ε * (N : ℝ) := by gcongr
    _ ≤ 1 := hboundN1

/-- Quantitative contradiction bound for the lower bound proof (`main.tex:344-389`): for any
`K ≥ 1` and any integer Rook Code `(p, q)` of size `n` with `|P + Q| ≤ K * n`, we have
`27 * triangleRemovalBound (1 / (36 * K^7)) * n ≤ 1`. -/
theorem rookCode_size_le_of_load_le {n : ℕ} {p q_seq : Fin n → ℤ} {K : ℝ}
    (hpq : IsRookCodeInt p q_seq) (hK : 1 ≤ K) (hload : (rookLoadInt p q_seq : ℝ) ≤ K * n) :
    27 * SimpleGraph.triangleRemovalBound (1 / (36 * K ^ 7)) * (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set P : Finset ℤ := Finset.univ.image p
  set Q : Finset ℤ := Finset.univ.image q_seq
  set D : Finset ℤ := P + Q - P - Q
  have hPcard : P.card = n := hpq.card_image_left
  have hQcard : Q.card = n := hpq.card_image_right
  have hPQ : ((P + Q).card : ℝ) ≤ K * n := by
    rwa [← rookLoadInt_eq_card_sumset p q_seq]
  have hN_le : (D.card : ℝ) ≤ K ^ 7 * n := card_sum_sub_le hPcard hQcard hPQ
  have h0D : (0 : ℤ) ∈ D := by
    have hp0 : p ⟨0, hn⟩ ∈ P := Finset.mem_image_of_mem p (Finset.mem_univ _)
    have hq0 : q_seq ⟨0, hn⟩ ∈ Q := Finset.mem_image_of_mem q_seq (Finset.mem_univ _)
    have h1 : p ⟨0, hn⟩ + q_seq ⟨0, hn⟩ ∈ P + Q := Finset.add_mem_add hp0 hq0
    have h2 : p ⟨0, hn⟩ + q_seq ⟨0, hn⟩ - p ⟨0, hn⟩ ∈ P + Q - P := Finset.sub_mem_sub h1 hp0
    have h3 : p ⟨0, hn⟩ + q_seq ⟨0, hn⟩ - p ⟨0, hn⟩ - q_seq ⟨0, hn⟩ ∈ D :=
      Finset.sub_mem_sub h2 hq0
    convert h3 using 1
    ring
  have hn_le_N : n ≤ D.card := by
    let p0 := p ⟨0, hn⟩
    let q0 := q_seq ⟨0, hn⟩
    have hp0 : p0 ∈ P := Finset.mem_image_of_mem p (Finset.mem_univ _)
    have hq0 : q0 ∈ Q := Finset.mem_image_of_mem q_seq (Finset.mem_univ _)
    have hsub : P.image (fun x ↦ x - p0) ⊆ D := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have h1 : x + q0 ∈ P + Q := Finset.add_mem_add hx hq0
      have h2 : x + q0 - p0 ∈ P + Q - P := Finset.sub_mem_sub h1 hp0
      have h3 : x + q0 - p0 - q0 ∈ D := Finset.sub_mem_sub h2 hq0
      convert h3 using 1
      ring
    calc
      n = P.card := hPcard.symm
      _ = (P.image (fun x ↦ x - p0)).card :=
        (Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)).symm
      _ ≤ D.card := Finset.card_le_card hsub
  have hNpos : 0 < D.card := lt_of_lt_of_le hn hn_le_N
  have : NeZero D.card := ⟨hNpos.ne'⟩
  let M : ℕ := D.sup (fun x ↦ x.natAbs)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 3 (M + 1))
  have hq_odd : 2 < q := lt_of_lt_of_le (by decide) (le_trans (le_max_left _ _) hq_ge)
  have hq_gt : ∀ x ∈ D, |x| < (q : ℤ) := by
    intro x hx
    have hleM : x.natAbs ≤ M := Finset.le_sup (f := fun y : ℤ ↦ y.natAbs) hx
    have hMlt : M + 1 ≤ q := le_trans (le_max_right _ _) hq_ge
    have habs : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
    omega
  obtain ⟨lam, _, hlam⟩ := exists_good_lam h0D hq_prime hq_odd hq_gt
  obtain ⟨T', hT'card, hT'bound⟩ := exists_good_subset_quad_bound hq_prime hq_odd lam p q_seq
  let ψ : ℤ → ZMod D.card := fun x ↦ (modHash q lam x : ZMod D.card)
  have hpsi_eq : ∀ i ∈ T', ∀ j ∈ T', ∀ k ∈ T',
      ψ (p k) + ψ (q_seq k) = ψ (p i) + ψ (q_seq j) → i = k ∧ j = k := by
    intro i hi j hj k hk heq
    let S : ℤ := modHash q lam (p k) + modHash q lam (q_seq k) -
      modHash q lam (p i) - modHash q lam (q_seq j)
    have hSZ : (S : ZMod D.card) = 0 := by
      dsimp [S]
      push_cast
      dsimp [ψ] at heq
      linear_combination heq
    have hNdvd : (D.card : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S D.card).mp hSZ
    have hSabs : |S| < (q : ℤ) := by
      have hb := hT'bound i hi j hj k hk
      have hSeq : S = modHash q lam (p k) - modHash q lam (p i) +
          modHash q lam (q_seq k) - modHash q lam (q_seq j) := by dsimp [S]; ring
      rwa [hSeq]
    have hmem1 : p k + q_seq k - p i - q_seq j ∈ D :=
      Finset.sub_mem_sub
        (Finset.sub_mem_sub
          (Finset.add_mem_add (Finset.mem_image_of_mem p (Finset.mem_univ k))
            (Finset.mem_image_of_mem q_seq (Finset.mem_univ k)))
          (Finset.mem_image_of_mem p (Finset.mem_univ i)))
        (Finset.mem_image_of_mem q_seq (Finset.mem_univ j))
    have hmem2 : p i + q_seq j - p k - q_seq k ∈ D :=
      Finset.sub_mem_sub
        (Finset.sub_mem_sub
          (Finset.add_mem_add (Finset.mem_image_of_mem p (Finset.mem_univ i))
            (Finset.mem_image_of_mem q_seq (Finset.mem_univ j)))
          (Finset.mem_image_of_mem p (Finset.mem_univ k)))
        (Finset.mem_image_of_mem q_seq (Finset.mem_univ k))
    have hsum_eq : p k + q_seq k = p i + q_seq j := by
      rcases le_or_gt 0 S with hS0 | hSneg
      · have hSlt : S < (q : ℤ) := (abs_lt.mp hSabs).2
        have hhash : S = modHash q lam (p k + q_seq k - p i - q_seq j) :=
          modHash_four_term_eq q lam (p k) (q_seq k) (p i) (q_seq j) hS0 hSlt
        have hzero := hlam _ hmem1 (hhash ▸ hNdvd)
        omega
      · have hneg0 : 0 ≤ -S := by omega
        have hneglt : -S < (q : ℤ) := by have := (abs_lt.mp hSabs).1; omega
        have hnegEq : -S = modHash q lam (p i) + modHash q lam (q_seq j) -
            modHash q lam (p k) - modHash q lam (q_seq k) := by dsimp [S]; ring
        have hhash : -S = modHash q lam (p i + q_seq j - p k - q_seq k) := by
          rw [hnegEq]
          exact modHash_four_term_eq q lam (p i) (q_seq j) (p k) (q_seq k)
            (hnegEq ▸ hneg0) (hnegEq ▸ hneglt)
        have hNdvd' : (D.card : ℤ) ∣ -S := dvd_neg.mpr hNdvd
        have hzero := hlam _ hmem2 (hhash ▸ hNdvd')
        omega
    exact hpq.eq_of_add_eq hsum_eq
  exact tripartite_removal_bound hK hn_le_N hN_le T' hT'card (ψ ∘ p) (ψ ∘ q_seq) hpsi_eq

/-! ### Main Lower Bound Theorems (`theorem:lower` and `thm:x`) -/

/-- Theorem 1.2 (`theorem:lower`, `main.tex:226-229`, generalized without requiring `0 ∈ P, Q`):
for every constant `K : ℝ`, there exists `n₀ : ℕ` such that every integer Rook Code `(p, q)` of
size `n ≥ n₀` has sumset load `|P + Q| > K * n`. -/
theorem sumset_superlinear (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p q : Fin n → ℤ, IsRookCodeInt p q →
      K * (n : ℝ) < (rookLoadInt p q : ℝ) := by
  let K' : ℝ := max 1 K
  have hK'1 : 1 ≤ K' := le_max_left 1 K
  have hKK' : K ≤ K' := le_max_right 1 K
  set δ : ℝ := SimpleGraph.triangleRemovalBound (1 / (36 * K' ^ 7))
  have hδpos : 0 < δ := SimpleGraph.triangleRemovalBound_pos (by positivity)
  refine ⟨Nat.floor (1 / (27 * δ)) + 1, fun n hn p q hpq ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hle' : (rookLoadInt p q : ℝ) ≤ K' * (n : ℝ) :=
    hle.trans (mul_le_mul_of_nonneg_right hKK' (Nat.cast_nonneg n))
  have hbd := rookCode_size_le_of_load_le hpq hK'1 hle'
  have hn_gt : 1 / (27 * δ) < (n : ℝ) := by
    have h1 : (Nat.floor (1 / (27 * δ)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h1
  have h27 : (0 : ℝ) < 27 * δ := by positivity
  have hgt1 : 1 < 27 * δ * (n : ℝ) := by
    have := (div_lt_iff₀ h27).mp hn_gt
    linarith
  linarith

/-- Theorem 1.2 (`theorem:lower`, `main.tex:226-229`, literal statement with `0 ∈ P` and `0 ∈ Q`):
for every `K : ℝ`, eventually every decodable `(p, q)` with `0 ∈ P` and `0 ∈ Q` satisfies
`K * n < |P + Q|`. -/
theorem sumset_superlinear_zero_mem (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p q : Fin n → ℤ,
      (0 : ℤ) ∈ Finset.univ.image p → (0 : ℤ) ∈ Finset.univ.image q →
      IsRookCodeInt p q → K * (n : ℝ) < (rookLoadInt p q : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := sumset_superlinear K
  exact ⟨n₀, fun n hn p q _ _ hpq ↦ hn₀ n hn p q hpq⟩

/-- Theorem 1.1 (`thm:x`, `main.tex:216-220`, threshold form): for every constant `K : ℝ`,
there exists `n₀ : ℕ` such that `K * n < Recovery_{Rook-Codes}(n)` for all `n ≥ n₀`. -/
theorem rookRecoveryThreshold_gt_linear (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, K * (n : ℝ) < (rookRecoveryThreshold n : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := sumset_superlinear K
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨p, q, hpq, hload⟩ := exists_rookCode_load_eq n
  rw [← hload, ← rookLoadInt_natCast p q]
  exact hn₀ n hn _ _ (isRookCode_iff_int.mp hpq)

/-- Theorem 1.1 (`thm:x`, `main.tex:216-220`, `ω(n)` asymptotic form):
`Recovery_{Rook-Codes}(n) = ω(n)`, formalized as `n = o(Recovery_{Rook-Codes}(n))`. -/
theorem rookRecoveryThreshold_superlinear :
    (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (rookRecoveryThreshold n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨n₀, hn₀⟩ := rookRecoveryThreshold_gt_linear (1 / c)
  rw [Filter.eventually_atTop]
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hgt := hn₀ n hn
  have hle : (1 / c) * (n : ℝ) ≤ (rookRecoveryThreshold n : ℝ) := hgt.le
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hc] at hle
  linarith

end Papers.arxiv_2312_16460
