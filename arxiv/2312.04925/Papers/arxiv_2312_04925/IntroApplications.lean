/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kwan and Yuval Wigderson, "The
   inertia bound is far from tight", arXiv:2312.04925 (v3), https://arxiv.org/abs/2312.04925v3.
   Original paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence
public import Papers.arxiv_2312_04925.Preliminaries
public import Papers.arxiv_2312_04925.QuantumAndPolarity

import Papers.arxiv_2312_04925.MainTheorem
import Papers.arxiv_2312_04925.PaleySinkovic

/-!
# Main Applications, Godsil's Question, and Concluding Remarks

This module completes the formalization of Kwan–Wigderson (2023), *The inertia bound is far from
tight* (`main.tex`), assembling:

1. **Main introduction theorem (`thm:intro main`)**:
   `SimpleGraph.exists_regular_girthFive_ratio_vs_inertia` combines
   `SimpleGraph.girthFive_nonnegInertia_ge`, `SimpleGraph.polarityNonSquareGraph_ratio_bound`, and
   the infinitude of primes `p ≡ 3 (mod 4)` to exhibit arbitrarily large regular graphs with
   `α(G) ≤ α_q(G) ≤ |λ_min / (λ_max - λ_min)| * n ≤ 4 * n^(3/4)` and `n / 4 ≤ n_{≥ 0}(A)` for all
   Hermitian weighted adjacency matrices `A`.
2. **Negative answer to Godsil's question (`qu:godsil`)**:
   `SimpleGraph.not_godsil_inertia_tightness` proves `¬ GodsilInertiaTightnessQuestion` using
   Sinkovic's theorem on `paley17` (`SimpleGraph.four_le_nonnegInertia_paley17`).
3. **Concluding remarks and Section 4 conjectures
   (`sec:conclusion`, `conj:random`, `conj:alpha 2`)**:
   - `SimpleGraph.exists_weightedAdjSet_nonnegInertia_eq_of_cliqueCover`: Alon's observation that
     a clique cover of size `m` yields a weighted adjacency matrix with `n_{≥ 0}(W) = m`.
   - `SimpleGraph.not_exists_inertia_bound_of_indepNum_of_inertiaUnboundedOnAlphaTwo`: under
     `SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture`, no function of `α(G)` can upper-bound
     the inertia bound.
   - Canonical Layer 3 conjectures `SimpleGraph.InertiaRandomGraphConjecture` (`conj:random`) and
     `SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture` (`conj:alpha 2`) are re-exported from
     `PaperLib.Combinatorics.SpectralGraph.QuantumIndependence`.
4. **Intended-domain witness**:
   `SimpleGraph.polarityNonSquareGraph_seven_witness` constructs the `28`-vertex, `3`-regular
   graph `polarityNonSquareGraph 7` on `Fin 28` and pairs it with a nonzero complex Hermitian
   weighted adjacency matrix satisfying every hypothesis and conclusion of `thm:intro main`.

## Main declarations

- `SimpleGraph.exists_regular_girthFive_ratio_vs_inertia`
- `SimpleGraph.not_godsil_inertia_tightness`
- `SimpleGraph.exists_weightedAdjSet_nonnegInertia_eq_of_cliqueCover`
- `SimpleGraph.not_exists_inertia_bound_of_indepNum_of_inertiaUnboundedOnAlphaTwo`
- `SimpleGraph.polarityNonSquareGraph_seven_witness`

## Source correspondence

Corresponds to `main.tex`:
- `\label{qu:godsil}` (negative resolution): `SimpleGraph.not_godsil_inertia_tightness`.
- `\label{thm:intro main}`: `SimpleGraph.exists_regular_girthFive_ratio_vs_inertia`.
- `\label{sec:conclusion}` (Alon's clique-cover remark):
  `SimpleGraph.exists_weightedAdjSet_nonnegInertia_eq_of_cliqueCover`.
- `\label{conj:random}`: `SimpleGraph.InertiaRandomGraphConjecture` (imported from
  `PaperLib.Combinatorics.SpectralGraph.QuantumIndependence`).
- `\label{conj:alpha 2}`: `SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture` (imported from
  `PaperLib.Combinatorics.SpectralGraph.QuantumIndependence`), with conditional consequence
  `SimpleGraph.not_exists_inertia_bound_of_indepNum_of_inertiaUnboundedOnAlphaTwo`.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_2312_04925

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Graph Isomorphism Transport Helpers -/

section IsoTransport

private lemma iso_indepNum_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.indepNum = G₂.indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G₁.exists_isNIndepSet_indepNum
    have hmap : G₂.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (by simpa using hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (by simpa using hy) with ⟨b, hb, rfl⟩
      intro hadj
      exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
    simpa [hs.card_eq] using hmap.card_le_indepNum
  · obtain ⟨s, hs⟩ := G₂.exists_isNIndepSet_indepNum
    have hmap : G₁.IsIndepSet ((s.map e.symm.toEquiv.toEmbedding : Finset V₁) : Set V₁) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (by simpa using hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (by simpa using hy) with ⟨b, hb, rfl⟩
      intro hadj
      exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)
    simpa [hs.card_eq] using hmap.card_le_indepNum

private lemma iso_quantumIndepNum_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.quantumIndepNum ≤ G₂.quantumIndepNum := by
  rw [quantumIndepNum_def, quantumIndepNum_def]
  by_cases hne : {m : ℕ | ∃ d P, G₁.IsQuantumIndepSet d m P}.Nonempty
  · refine csSup_le hne fun m ⟨d, P, hP⟩ ↦ le_csSup G₂.bddAbove_isQuantumIndepSet ⟨d, ?_, ?_⟩
    · exact fun i v ↦ P i (e.symm v)
    · rw [isQuantumIndepSet_iff] at hP ⊢
      rcases hP with ⟨hd, hproj, hsum, hdisj⟩
      refine ⟨hd, fun i v ↦ hproj i (e.symm v), fun i ↦ ?_, fun i j u v hij huv ↦ ?_⟩
      · simpa using (Equiv.sum_comp e.symm.toEquiv (fun x ↦ P i x)).trans (hsum i)
      · refine hdisj i j (e.symm u) (e.symm v) hij ?_
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (e.symm.map_adj_iff.mpr hadj)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma iso_quantumIndepNum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.quantumIndepNum = G₂.quantumIndepNum :=
  le_antisymm (iso_quantumIndepNum_le e) (iso_quantumIndepNum_le e.symm)

private lemma eigenvalues₀_adjMatrix_map {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (e : V₁ ≃ V₂) [DecidableRel (G₁.map e.toEmbedding).Adj]
    (i : Fin (Fintype.card V₂)) :
    ((G₁.map e.toEmbedding).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i =
      (G₁.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        (Fin.cast (Fintype.card_congr e).symm i) := by
  let G₂ := G₁.map e.toEmbedding
  let he_iso : G₁ ≃g G₂ := Iso.map e G₁
  have hmat : G₂.adjMatrix ℝ = (G₁.adjMatrix ℝ).reindex e e := by
    ext u v
    simp only [G₂, adjMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    congr 1
    have hu : u = he_iso (e.symm u) := by
      change u = (Iso.map e G₁) (e.symm u)
      rw [Iso.map_apply, e.apply_symm_apply]
    have hv : v = he_iso (e.symm v) := by
      change v = (Iso.map e G₁) (e.symm v)
      rw [Iso.map_apply, e.apply_symm_apply]
    conv_lhs => rw [hu, hv]
    exact propext he_iso.map_adj_iff
  have hA₁ := (G₁.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hA₂ := (G₂.isSymm_adjMatrix (α := ℝ)).isHermitian
  have hinc := Matrix.IsHermitian.eigenvaluesInc_reindex hA₁ e i.rev
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hmat hA₂ (hA₁.reindex e)
  have hrev_val :
      (Fin.cast (Fintype.card_congr e).symm i.rev).rev =
        Fin.cast (Fintype.card_congr e).symm i := by
    ext
    simp only [Fin.val_rev, Fin.val_cast]
    have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr e
    have hi : i.1 < Fintype.card V₂ := i.2
    omega
  calc hA₂.eigenvalues₀ i
      = hA₂.eigenvaluesInc i.rev := (hA₂.eigenvaluesInc_rev_eq_eigenvalues₀ i).symm
    _ = (hA₁.reindex e).eigenvaluesInc i.rev := congrFun hcongr i.rev
    _ = hA₁.eigenvaluesInc (Fin.cast (Fintype.card_congr e).symm i.rev) := hinc
    _ = hA₁.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm i.rev).rev := by
          rw [← hA₁.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev]
    _ = hA₁.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm i) := by rw [hrev_val]

end IsoTransport

/-! ### 2. Infinitely Many Primes `p ≡ 3 (mod 4)` and `thm:intro main` -/

section IntroMain

private lemma exists_prime_factor_mod_four_eq_three :
    ∀ n : ℕ, n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn2 : 2 ≤ n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n := Nat.minFac_dvd n
    have hp_odd : p ≠ 2 := by
      intro hp2
      have h2 : 2 ∣ n := hp2 ▸ hp_dvd
      omega
    have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_odd
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · let m := n / p
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hm_mul : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hm_mod4 : m % 4 = 3 := by
        have hmul : (p * m) % 4 = ((p % 4) * (m % 4)) % 4 := Nat.mul_mod p m 4
        rw [hm_mul, hn, hp1, one_mul] at hmul
        omega
      obtain ⟨q, hq_prime, hq_dvd_m, hq_mod4⟩ := ih m hm_lt hm_mod4
      exact ⟨q, hq_prime, hq_dvd_m.trans (Nat.div_dvd_of_dvd hp_dvd), hq_mod4⟩
    · exact ⟨p, hp, hp_dvd, hp3⟩

private lemma exists_prime_mod_four_eq_three_ge (M : ℕ) :
    ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ p % 4 = 3 := by
  let m := max M 2
  have hm_pos : 0 < Nat.factorial m := Nat.factorial_pos m
  let K : ℕ := 4 * Nat.factorial m - 1
  have hK_mod4 : K % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp_dvd, hp_mod4⟩ := exists_prime_factor_mod_four_eq_three K hK_mod4
  have hp_gt_m : m < p := by
    by_contra! hle
    have hp_dvd_fac : p ∣ Nat.factorial m := Nat.dvd_factorial hp_prime.pos hle
    have hp_dvd_4fac : p ∣ 4 * Nat.factorial m := dvd_mul_of_dvd_right hp_dvd_fac 4
    have hsub : 4 * Nat.factorial m - K = 1 := by omega
    have hp_dvd_one : p ∣ 1 := hsub ▸ Nat.dvd_sub hp_dvd_4fac hp_dvd
    exact hp_prime.not_dvd_one hp_dvd_one
  exact ⟨p, by omega, hp_prime, hp_mod4⟩

/-- **Main application (`thm:intro main`)**: for infinitely many positive integers `n`, there
exists an `n`-vertex regular graph `G` whose ordinary adjacency matrix has minimum and maximum
eigenvalues `lmin` and `lmax` satisfying
`α(G) ≤ α_q(G) ≤ |lmin / (lmax - lmin)| * n ≤ 4 * n^(3/4)`, while every Hermitian weighted
adjacency matrix `A ∈ G.hermitianWeightedAdjSet` satisfies `n / 4 ≤ n_{≥ 0}(A)`. -/
theorem exists_regular_girthFive_ratio_vs_inertia :
    ∀ N : ℕ, ∃ n ≥ N, ∃ (hn : 0 < n) (G : SimpleGraph (Fin n)) (d : ℕ),
      @SimpleGraph.IsRegularOfDegree _ G (fun _ ↦ Fintype.ofFinite _) d ∧
      (let hAdj := Matrix.IsSymm.isHermitian
         (@SimpleGraph.isSymm_adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _)
       let lmin := hAdj.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn Nat.one_pos⟩
       let lmax := hAdj.eigenvalues₀ ⟨0, by simpa using hn⟩
       (G.indepNum : ℝ) ≤ (G.quantumIndepNum : ℝ) ∧
         (G.quantumIndepNum : ℝ) ≤ |lmin / (lmax - lmin)| * (n : ℝ) ∧
         |lmin / (lmax - lmin)| * (n : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
        A ∈ G.hermitianWeightedAdjSet → (n : ℝ) / 4 ≤ hA.nonnegInertia := by
  classical
  intro N
  obtain ⟨p, hp_ge, hp_prime, hp4⟩ := exists_prime_mod_four_eq_three_ge (max 7 N)
  have : Fact p.Prime := ⟨hp_prime⟩
  let G₀ := polarityNonSquareGraph p
  let n := Fintype.card (polarityNonSquareVertex p)
  have hn_eq : n = p * (p + 1) / 2 := card_polarityNonSquareVertex p hp4
  have hn_pos : 0 < n := card_polarityNonSquareVertex_pos p hp4
  have hn_ge_N : N ≤ n := by
    have hp7 : 7 ≤ p := le_trans (le_max_left 7 N) hp_ge
    have hpN : N ≤ p := le_trans (le_max_right 7 N) hp_ge
    have h_le : p ≤ p * (p + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      nlinarith
    omega
  let e : polarityNonSquareVertex p ≃ Fin n := Fintype.equivFin (polarityNonSquareVertex p)
  let G : SimpleGraph (Fin n) := G₀.map e.toEmbedding
  let he_iso : G₀ ≃g G := Iso.map e G₀
  have hreg : @SimpleGraph.IsRegularOfDegree _ G (fun _ ↦ Fintype.ofFinite _) ((p - 1) / 2) := by
    intro v
    have hdeg_inst : @SimpleGraph.degree _ G v (Fintype.ofFinite _) = G.degree v := by
      convert rfl
    have hdeg : G.degree v = G₀.degree (he_iso.symm v) := (he_iso.symm.degree_eq v).symm
    exact hdeg_inst.trans
      (hdeg.trans (isRegularOfDegree_polarityNonSquareGraph p hp4 (he_iso.symm v)))
  have hind_eq : G.indepNum = G₀.indepNum := (iso_indepNum_eq he_iso).symm
  have hq_eq : G.quantumIndepNum = G₀.quantumIndepNum := (iso_quantumIndepNum_eq he_iso).symm
  have hcard_eq : Fintype.card (polarityNonSquareVertex p) = Fintype.card (Fin n) :=
    Fintype.card_congr e
  have hmat_eq :
      @SimpleGraph.adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _ =
        (G₀.map e.toEmbedding).adjMatrix ℝ := by
    ext a b
    simp [G, adjMatrix_apply]
  let hAdj1 := Matrix.IsSymm.isHermitian
    (@SimpleGraph.isSymm_adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _)
  let hAdj2 := ((G₀.map e.toEmbedding).isSymm_adjMatrix (α := ℝ)).isHermitian
  have hinc_eq : hAdj1.eigenvaluesInc = hAdj2.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr hmat_eq hAdj1 hAdj2
  have hlmin_eq :
      hAdj1.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn_pos Nat.one_pos⟩ =
        ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
          ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ := by
    have h1 := @eigenvalues₀_adjMatrix_map _ _ _ _ _ _ G₀ _ e inferInstance
      ⟨n - 1, by simpa using Nat.sub_lt hn_pos Nat.one_pos⟩
    have h2 :
        (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            (Fin.cast hcard_eq.symm ⟨n - 1, by simpa using Nat.sub_lt hn_pos Nat.one_pos⟩) =
          (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ :=
      congrArg ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀) (Fin.ext rfl)
    calc hAdj1.eigenvalues₀ _
        = hAdj1.eigenvaluesInc _ := (hAdj1.eigenvaluesInc_rev_eq_eigenvalues₀ _).symm
      _ = hAdj2.eigenvaluesInc _ := congrFun hinc_eq _
      _ = hAdj2.eigenvalues₀ _ := hAdj2.eigenvaluesInc_rev_eq_eigenvalues₀ _
      _ = _ := h1.trans h2
  have hlmax_eq :
      hAdj1.eigenvalues₀ ⟨0, by simpa using hn_pos⟩ =
        ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀ ⟨0, hn_pos⟩ := by
    have h1 := @eigenvalues₀_adjMatrix_map _ _ _ _ _ _ G₀ _ e inferInstance
      ⟨0, by simpa using hn_pos⟩
    have h2 :
        (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            (Fin.cast hcard_eq.symm ⟨0, by simpa using hn_pos⟩) =
          (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, hn_pos⟩ :=
      congrArg ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀) (Fin.ext rfl)
    calc hAdj1.eigenvalues₀ _
        = hAdj1.eigenvaluesInc _ := (hAdj1.eigenvaluesInc_rev_eq_eigenvalues₀ _).symm
      _ = hAdj2.eigenvaluesInc _ := congrFun hinc_eq _
      _ = hAdj2.eigenvalues₀ _ := hAdj2.eigenvaluesInc_rev_eq_eigenvalues₀ _
      _ = _ := h1.trans h2
  have hratio := polarityNonSquareGraph_ratio_bound p hp4
  have hgirth₀ : (5 : ℕ∞) ≤ G₀.egirth := five_le_egirth_polarityNonSquareGraph p
  have hgirth : (5 : ℕ∞) ≤ G.egirth := by
    have hcont : G ⊑ G₀ := ⟨⟨⟨e.symm, fun {a b} h ↦ by
      have h' : G.Adj (he_iso (e.symm a)) (he_iso (e.symm b)) := by
        change G.Adj ((Iso.map e G₀) (e.symm a)) ((Iso.map e G₀) (e.symm b))
        rw [Iso.map_apply, Iso.map_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact h
      exact he_iso.map_adj_iff.mp h'⟩, e.symm.injective⟩⟩
    exact hgirth₀.trans hcont.egirth_le
  refine ⟨n, hn_ge_N, hn_pos, G, (p - 1) / 2, hreg, ?_, fun A hA hmem ↦ ?_⟩
  · dsimp only
    rw [hind_eq, hq_eq, hlmin_eq, hlmax_eq]
    exact hratio
  · simpa [Fintype.card_fin] using girthFive_nonnegInertia_ge hgirth hA hmem

end IntroMain

/-! ### 3. Negative Resolution of Godsil's Question (`qu:godsil`) -/

section GodsilNegative

/-- **Negative answer to Godsil's question (`qu:godsil`)**: there exists a finite simple graph
(`paley17` on `Fin 17`) admitting no real symmetric weighted adjacency matrix with
`n_{≥ 0}(A) = α(G)`. -/
theorem not_godsil_inertia_tightness : ¬ GodsilInertiaTightnessQuestion := by
  classical
  intro hgodsil
  let e : ZMod 17 ≃ Fin 17 := Fintype.equivFin (ZMod 17)
  let G : SimpleGraph (Fin 17) := paley17.map e.toEmbedding
  let he_iso : paley17 ≃g G := Iso.map e paley17
  obtain ⟨A, hA_mem, hA_eq⟩ := hgodsil 17 G
  let A₀ : Matrix (ZMod 17) (ZMod 17) ℝ := A.submatrix e e
  have hA_symm : A.IsSymm := (mem_weightedAdjSet_iff.mp hA_mem).1
  have hA₀_mem : A₀ ∈ paley17.weightedAdjSet := by
    rw [mem_weightedAdjSet_iff] at hA_mem ⊢
    refine ⟨hA_mem.1.submatrix e, fun u ↦ hA_mem.2.1 (e u), fun u v huv hna ↦ ?_⟩
    refine hA_mem.2.2 (e u) (e v) (fun h ↦ huv (e.injective h)) (fun hadj ↦ hna ?_)
    have hadj' : G.Adj (he_iso u) (he_iso v) := by
      change G.Adj ((Iso.map e paley17) u) ((Iso.map e paley17) v)
      rw [Iso.map_apply, Iso.map_apply]
      exact hadj
    exact he_iso.map_adj_iff.mp hadj'
  have hle : (mem_weightedAdjSet_iff.mp hA₀_mem).1.isHermitian.nonnegInertia ≤
      hA_symm.isHermitian.nonnegInertia :=
    hA_symm.isHermitian.nonnegInertia_submatrix_le e.toEmbedding
  have h4 := four_le_nonnegInertia_paley17 hA₀_mem
  have hind : G.indepNum = 3 := (iso_indepNum_eq he_iso).symm.trans paley17_indepNum
  have hle3 : hA_symm.isHermitian.nonnegInertia ≤ 3 := by
    rw [← hind, hA_eq]
  omega

end GodsilNegative

/-! ### 4. Concluding Remarks: Clique Covers and Section 4 Conjectures -/

section ConcludingRemarks

/-- **Alon's clique-cover inertia upper bound (`sec:conclusion`)**: if the vertex set of a finite
simple graph `G` is partitioned by a surjective map `c : V → Fin m` whose fibers are cliques of `G`,
then the block-clique adjacency matrix `W u v = 1` for `u ≠ v` with `c u = c v` belongs to
`G.weightedAdjSet` and satisfies `n_{≥ 0}(W) = m`. -/
theorem exists_weightedAdjSet_nonnegInertia_eq_of_cliqueCover {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (c : V → Fin m) (hc_surj : Function.Surjective c)
    (hc_clique : ∀ u v : V, c u = c v → u ≠ v → G.Adj u v) :
    ∃ (W : Matrix V V ℝ) (hW : W ∈ G.weightedAdjSet),
      (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia = m := by
  classical
  let W : Matrix V V ℝ := Matrix.of fun u v ↦ if u ≠ v ∧ c u = c v then 1 else 0
  have hW_symm : W.IsSymm := by
    ext u v
    simp only [W, Matrix.transpose_apply, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_comm.mp huv, ne_eq, not_false_eq_true, true_and, eq_comm]
  have hW_mem : W ∈ G.weightedAdjSet := by
    rw [mem_weightedAdjSet_iff]
    refine ⟨hW_symm, fun u ↦ by simp [W], fun u v huv hna ↦ ?_⟩
    have hcne : c u ≠ c v := fun h ↦ hna (hc_clique u v h huv)
    simp [W, hcne]
  have hW_herm := (mem_weightedAdjSet_iff.mp hW_mem).1.isHermitian
  let s : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun u : V ↦ c u = j).card
  have hs_pos : ∀ j : Fin m, 1 ≤ s j := fun j ↦ by
    obtain ⟨u, rfl⟩ := hc_surj j
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  let U : Submodule ℝ (V → ℝ) :=
    { carrier := {x : V → ℝ | ∀ u v : V, c u = c v → x u = x v}
      zero_mem' := fun _ _ _ ↦ rfl
      add_mem' := fun hx hy u v huv ↦ by simp [hx u v huv, hy u v huv]
      smul_mem' := fun a x hx u v huv ↦ by simp [hx u v huv] }
  let φ : (Fin m → ℝ) →ₗ[ℝ] U :=
    { toFun := fun y ↦ ⟨fun u ↦ y (c u), fun u v huv ↦ by simp [huv]⟩
      map_add' := fun y₁ y₂ ↦ by ext u; rfl
      map_smul' := fun a y ↦ by ext u; rfl }
  have hφ_inj : Function.Injective φ := fun y₁ y₂ h ↦ by
    ext j
    obtain ⟨u, rfl⟩ := hc_surj j
    exact congrFun (congrArg Subtype.val h) u
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    refine ⟨fun j ↦ x (hc_surj j).choose, Subtype.ext (funext fun u ↦ ?_)⟩
    exact hx _ u (hc_surj (c u)).choose_spec
  let eU : (Fin m → ℝ) ≃ₗ[ℝ] U := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hdimU : Module.finrank ℝ U = m := by
    rw [← eU.finrank_eq, Module.finrank_fin_fun]
  have hquad_eq : ∀ x : V → ℝ,
      x ⬝ᵥ (W *ᵥ x) =
        (∑ j : Fin m, (∑ u ∈ Finset.univ.filter (fun u ↦ c u = j), x u) ^ 2) -
          ∑ u : V, x u ^ 2 := fun x ↦ by
    have hfib : ∀ u : V, (W *ᵥ x) u =
        (∑ v ∈ Finset.univ.filter (fun v ↦ c v = c u), x v) - x u := fun u ↦ by
      simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply]
      have hite : ∀ v : V,
          (if u ≠ v ∧ c u = c v then (1 : ℝ) else 0) * x v =
            (if c v = c u then x v else 0) - (if v = u then x v else 0) := fun v ↦ by
        by_cases hvu : v = u
        · subst hvu; simp
        · by_cases hcv : c u = c v
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨Ne.symm hvu, hcv⟩)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcv.symm)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hvu h)), one_mul, sub_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcv h.2)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hcv h.symm)),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hvu h)), zero_mul, sub_self]
      have hite_sum :
          ∑ v : V, (if u ≠ v ∧ c u = c v then (1 : ℝ) else 0) * x v =
            (∑ v : V, if c v = c u then x v else 0) - ∑ v : V, if v = u then x v else 0 := by
        simp_rw [hite]
        rw [Finset.sum_sub_distrib]
      rw [hite_sum, ← Finset.sum_filter, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    simp only [dotProduct, hfib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_fiberwise Finset.univ c
        (fun u ↦ x u * ∑ v ∈ Finset.univ.filter (fun v ↦ c v = c u), x v)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hconst : ∀ u ∈ Finset.univ.filter (fun u : V ↦ c u = j),
          x u * ∑ v ∈ Finset.univ.filter (fun v ↦ c v = c u), x v =
            x u * ∑ v ∈ Finset.univ.filter (fun v ↦ c v = j), x v := fun u hu ↦ by
        rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, sq]
    · simp only [sq]
  have hU_nonneg : ∀ x ∈ U, 0 ≤ RCLike.re (star x ⬝ᵥ (W *ᵥ x)) := by
    intro x hx
    change 0 ≤ x ⬝ᵥ (W *ᵥ x)
    rw [hquad_eq x]
    have hsplit : ∑ u : V, x u ^ 2 =
        ∑ j : Fin m, ∑ u ∈ Finset.univ.filter (fun u ↦ c u = j), x u ^ 2 :=
      (Finset.sum_fiberwise Finset.univ c (fun u ↦ x u ^ 2)).symm
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    obtain ⟨u₀, hu₀⟩ := hc_surj j
    have hx_const : ∀ u ∈ Finset.univ.filter (fun u : V ↦ c u = j), x u = x u₀ := fun u hu ↦
      hx u u₀ ((Finset.mem_filter.mp hu).2.trans hu₀.symm)
    have hsum1 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ c u = j), x u = (s j : ℝ) * x u₀ := by
      rw [Finset.sum_congr rfl hx_const, Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ u ∈ Finset.univ.filter (fun u : V ↦ c u = j), x u ^ 2 =
        (s j : ℝ) * x u₀ ^ 2 := by
      rw [Finset.sum_congr rfl (fun u hu ↦ by rw [hx_const u hu]), Finset.sum_const, nsmul_eq_mul]
    rw [hsum1, hsum2]
    have hs1 : (1 : ℝ) ≤ (s j : ℝ) := by exact_mod_cast hs_pos j
    have hrewrite :
        ((s j : ℝ) * x u₀) ^ 2 - (s j : ℝ) * x u₀ ^ 2 =
          (s j : ℝ) * ((s j : ℝ) - 1) * x u₀ ^ 2 := by ring
    rw [hrewrite]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
  have hle_inert : m ≤ hW_herm.nonnegInertia := by
    rw [← hdimU]
    exact hW_herm.finrank_le_nonnegInertia_of_nonneg U hU_nonneg
  let K : Submodule ℝ (V → ℝ) :=
    { carrier := {x : V → ℝ | ∀ j : Fin m, ∑ u ∈ Finset.univ.filter (fun u ↦ c u = j), x u = 0}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hx hy j ↦ by simp [Finset.sum_add_distrib, hx j, hy j]
      smul_mem' := fun a x hx j ↦ by simp [← Finset.mul_sum, hx j] }
  have hW_neg_on_K : ∀ x ∈ K, x ≠ 0 → x ⬝ᵥ (W *ᵥ x) < 0 := fun x hx hx0 ↦ by
    rw [hquad_eq x]
    have h0 : ∑ j : Fin m, (∑ u ∈ Finset.univ.filter (fun u ↦ c u = j), x u) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx j, sq, mul_zero]
    rw [h0, zero_sub, neg_lt_zero]
    have hnz : ∃ u : V, x u ≠ 0 := by
      by_contra! hall
      exact hx0 (funext hall)
    obtain ⟨u₀, hu₀⟩ := hnz
    exact Finset.sum_pos' (fun u _ ↦ sq_nonneg (x u))
      ⟨u₀, Finset.mem_univ u₀, sq_pos_of_ne_zero hu₀⟩
  let fK : (V → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x j ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ c u = j), x u
      map_add' := fun x₁ x₂ ↦ funext fun j ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun a x ↦ funext fun j ↦ by simp [← Finset.mul_sum] }
  have hker_eq : LinearMap.ker fK = K := by
    ext x
    simp [fK, K, funext_iff]
  have hK_dim_ge : Fintype.card V - m ≤ Module.finrank ℝ K := by
    have hrk := fK.finrank_range_add_finrank_ker
    rw [hker_eq, Module.finrank_fintype_fun_eq_card] at hrk
    have hr_le : Module.finrank ℝ (LinearMap.range fK) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range fK)
    omega
  have hK_le_neg : Module.finrank ℝ K ≤ hW_herm.negInertia := by
    let L := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
    let K_euc : Submodule ℝ (EuclideanSpace ℝ V) := K.map L.toLinearMap
    let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW_herm
    let b := hS.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let sPos : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun i ↦ 0 ≤ hW_herm.eigenvalues₀ i
    let Wpos : Submodule ℝ (EuclideanSpace ℝ V) :=
      Submodule.span ℝ (Set.range fun i : sPos ↦ b i.1)
    have hdisj_euc : Disjoint K_euc Wpos := by
      rw [Submodule.disjoint_def]
      rintro y ⟨x, hx, rfl⟩ hyW
      by_contra hy0
      have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
      have hlt : x ⬝ᵥ (W *ᵥ x) < 0 := hW_neg_on_K x hx hx0
      have hinner : ⟪L x, W.toEuclideanLin (L x)⟫_ℝ = x ⬝ᵥ (W *ᵥ x) := by
        simp only [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, dotProduct, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hge : 0 ≤ ⟪L x, W.toEuclideanLin (L x)⟫_ℝ := by
        rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyW with ⟨α, hα⟩
        have hy_eq : L x = ∑ i : sPos, α i • b i.1 := hα.symm
        rw [hy_eq]
        have hW_b : ∀ i : sPos,
            W.toEuclideanLin (b i.1) = hW_herm.eigenvalues₀ i.1 • b i.1 := fun i ↦
          hS.apply_eigenvectorBasis finrank_euclideanSpace i.1
        rw [map_sum, inner_sum]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [map_smul, hW_b i, real_inner_smul_right, real_inner_smul_right, sum_inner,
          Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i.1,
            one_pow, mul_one]
          have hi_nonneg : 0 ≤ hW_herm.eigenvalues₀ i.1 := (Finset.mem_filter.mp i.2).2
          have hsq : 0 ≤ α i * (hW_herm.eigenvalues₀ i.1 * α i) := by
            have : α i * (hW_herm.eigenvalues₀ i.1 * α i) =
                α i ^ 2 * hW_herm.eigenvalues₀ i.1 := by ring
            rw [this]
            exact mul_nonneg (sq_nonneg _) hi_nonneg
          exact hsq
        · intro j _ hji
          have hne : j.1 ≠ i.1 := fun h ↦ hji (Subtype.ext h)
          rw [real_inner_smul_left, b.orthonormal.inner_eq_zero hne, mul_zero]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      linarith
    have hsum_le : Module.finrank ℝ K_euc + Module.finrank ℝ Wpos ≤ Fintype.card V := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq K_euc Wpos
      rw [hdisj_euc.eq_bot, finrank_bot, add_zero] at h
      have hle' : Module.finrank ℝ ↥(K_euc ⊔ Wpos) ≤
          Module.finrank ℝ (EuclideanSpace ℝ V) := Submodule.finrank_le (K_euc ⊔ Wpos)
      rw [finrank_euclideanSpace] at hle'
      omega
    have hK_euc_fin : Module.finrank ℝ K_euc = Module.finrank ℝ K :=
      (Submodule.equivMapOfInjective L.toLinearMap L.injective K).symm.finrank_eq
    have hWpos_card : Module.finrank ℝ Wpos = hW_herm.nonnegInertia := by
      have hli : LinearIndependent ℝ (fun i : sPos ↦ b i.1) :=
        b.orthonormal.linearIndependent.comp Subtype.val Subtype.coe_injective
      rw [finrank_span_eq_card hli, Fintype.card_coe, hW_herm.nonnegInertia_def]
      refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ e.injective h) (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
      · simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [Matrix.IsHermitian.eigenvalues, e] using hi
      · simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [Matrix.IsHermitian.eigenvalues, e] using hj
    rw [hW_herm.nonnegInertia_eq_card_sub_negInertia] at hWpos_card
    have hsum_in := hW_herm.posInertia_add_negInertia_add_nullity
    have hcard_le : hW_herm.negInertia ≤ Fintype.card V := by omega
    omega
  have hge_inert : hW_herm.nonnegInertia ≤ m := by
    rw [hW_herm.nonnegInertia_eq_card_sub_negInertia]
    omega
  exact ⟨W, hW_mem, le_antisymm hge_inert hle_inert⟩

/-- **Conditional consequence of `conj:alpha 2` (`sec:conclusion`)**: assuming
`SimpleGraph.InertiaUnboundedOnAlphaTwoConjecture`, no function `f : ℕ → ℕ` can upper-bound the
minimum real symmetric inertia `n_{≥ 0}(W)` in terms of `α(G)` alone. -/
theorem not_exists_inertia_bound_of_indepNum_of_inertiaUnboundedOnAlphaTwo
    (hconj : InertiaUnboundedOnAlphaTwoConjecture) :
    ¬ ∃ f : ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ (W : Matrix (Fin n) (Fin n) ℝ) (hW : W ∈ G.weightedAdjSet),
        (mem_weightedAdjSet_iff.mp hW).1.isHermitian.nonnegInertia ≤ f G.indepNum := by
  rintro ⟨f, hf⟩
  obtain ⟨n, G, hind, hge⟩ := hconj (f 2 + 1)
  obtain ⟨W, hW, hle⟩ := hf n G
  have hbig := hge W hW
  rw [hind] at hle
  omega

end ConcludingRemarks

/-! ### 5. Intended-Domain Joint Non-Vacuity Witness at `p = 7` -/

section Witness

/-- Concrete intended-domain joint non-vacuity witness for `thm:intro main` at `p = 7`:
`polarityNonSquareGraph 7` transported to `Fin 28` is `3`-regular, has extended girth at least
`5`, satisfies `α(G) ≤ α_q(G) ≤ |λ_min / (λ_max - λ_min)| * 28 ≤ 4 * 28^(3/4)`, and admits a
nonzero strictly complex Hermitian weighted adjacency matrix achieving
`28 / 4 = 7 ≤ n_{≥ 0}(A)`. -/
theorem polarityNonSquareGraph_seven_witness :
    ∃ (G : SimpleGraph (Fin 28)),
      @SimpleGraph.IsRegularOfDegree _ G (fun _ ↦ Fintype.ofFinite _) 3 ∧
      (5 : ℕ∞) ≤ G.egirth ∧
      (let hAdj := Matrix.IsSymm.isHermitian
         (@SimpleGraph.isSymm_adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _)
       let lmin := hAdj.eigenvalues₀ ⟨27, by decide⟩
       let lmax := hAdj.eigenvalues₀ ⟨0, by decide⟩
       (G.indepNum : ℝ) ≤ (G.quantumIndepNum : ℝ) ∧
         (G.quantumIndepNum : ℝ) ≤ |lmin / (lmax - lmin)| * (28 : ℝ) ∧
         |lmin / (lmax - lmin)| * (28 : ℝ) ≤ 4 * (28 : ℝ) ^ ((3 : ℝ) / 4)) ∧
      ∃ (A : Matrix (Fin 28) (Fin 28) ℂ) (hA : A.IsHermitian),
        A ≠ 0 ∧ A ∈ G.hermitianWeightedAdjSet ∧ (28 : ℝ) / 4 ≤ hA.nonnegInertia := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let G₀ := polarityNonSquareGraph 7
  have hn28 : Fintype.card (polarityNonSquareVertex 7) = 28 := by
    simpa using card_polarityNonSquareVertex 7 rfl
  let e : polarityNonSquareVertex 7 ≃ Fin 28 := Fintype.equivOfCardEq (by simp [hn28])
  let G : SimpleGraph (Fin 28) := G₀.map e.toEmbedding
  let he_iso : G₀ ≃g G := Iso.map e G₀
  have hreg3 : @SimpleGraph.IsRegularOfDegree _ G (fun _ ↦ Fintype.ofFinite _) 3 := by
    intro v
    have hdeg_inst : @SimpleGraph.degree _ G v (Fintype.ofFinite _) = G.degree v := by
      convert rfl
    have hdeg : G.degree v = G₀.degree (he_iso.symm v) := (he_iso.symm.degree_eq v).symm
    have hreg₀ := isRegularOfDegree_polarityNonSquareGraph 7 rfl (he_iso.symm v)
    exact hdeg_inst.trans (hdeg.trans (by simpa using hreg₀))
  have hgirth5 : (5 : ℕ∞) ≤ G.egirth := by
    have hg₀ := five_le_egirth_polarityNonSquareGraph 7
    have hcont : G ⊑ G₀ := ⟨⟨⟨e.symm, fun {a b} h ↦ by
      have h' : G.Adj (he_iso (e.symm a)) (he_iso (e.symm b)) := by
        change G.Adj ((Iso.map e G₀) (e.symm a)) ((Iso.map e G₀) (e.symm b))
        rw [Iso.map_apply, Iso.map_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact h
      exact he_iso.map_adj_iff.mp h'⟩, e.symm.injective⟩⟩
    exact hg₀.trans hcont.egirth_le
  have hratio := polarityNonSquareGraph_ratio_bound 7 rfl
  have hind_eq : G.indepNum = G₀.indepNum := (iso_indepNum_eq he_iso).symm
  have hq_eq : G.quantumIndepNum = G₀.quantumIndepNum := (iso_quantumIndepNum_eq he_iso).symm
  have hcard_eq : Fintype.card (polarityNonSquareVertex 7) = Fintype.card (Fin 28) :=
    Fintype.card_congr e
  have hmat_eq :
      @SimpleGraph.adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _ =
        (G₀.map e.toEmbedding).adjMatrix ℝ := by
    ext a b
    simp [G, adjMatrix_apply]
  let hAdj1 := Matrix.IsSymm.isHermitian
    (@SimpleGraph.isSymm_adjMatrix ℝ _ G (Classical.decRel G.Adj) _ _)
  let hAdj2 := ((G₀.map e.toEmbedding).isSymm_adjMatrix (α := ℝ)).isHermitian
  have hinc_eq : hAdj1.eigenvaluesInc = hAdj2.eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr hmat_eq hAdj1 hAdj2
  have hlmin_eq :
      hAdj1.eigenvalues₀ ⟨27, by decide⟩ =
        ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
          ⟨Fintype.card (polarityNonSquareVertex 7) - 1,
            Nat.sub_lt (card_polarityNonSquareVertex_pos 7 rfl) one_pos⟩ := by
    have h1 := @eigenvalues₀_adjMatrix_map _ _ _ _ _ _ G₀ _ e inferInstance
      ⟨27, by decide⟩
    have h2 :
        (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            (Fin.cast hcard_eq.symm ⟨27, by decide⟩) =
          (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            ⟨Fintype.card (polarityNonSquareVertex 7) - 1,
              Nat.sub_lt (card_polarityNonSquareVertex_pos 7 rfl) one_pos⟩ :=
      congrArg ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀)
        (Fin.ext (by simp [hn28]))
    calc hAdj1.eigenvalues₀ _
        = hAdj1.eigenvaluesInc _ := (hAdj1.eigenvaluesInc_rev_eq_eigenvalues₀ _).symm
      _ = hAdj2.eigenvaluesInc _ := congrFun hinc_eq _
      _ = hAdj2.eigenvalues₀ _ := hAdj2.eigenvaluesInc_rev_eq_eigenvalues₀ _
      _ = _ := h1.trans h2
  have hlmax_eq :
      hAdj1.eigenvalues₀ ⟨0, by decide⟩ =
        ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀
          ⟨0, card_polarityNonSquareVertex_pos 7 rfl⟩ := by
    have h1 := @eigenvalues₀_adjMatrix_map _ _ _ _ _ _ G₀ _ e inferInstance
      ⟨0, by decide⟩
    have h2 :
        (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            (Fin.cast hcard_eq.symm ⟨0, by decide⟩) =
          (G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
            ⟨0, card_polarityNonSquareVertex_pos 7 rfl⟩ :=
      congrArg ((G₀.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀) (Fin.ext rfl)
    calc hAdj1.eigenvalues₀ _
        = hAdj1.eigenvaluesInc _ := (hAdj1.eigenvaluesInc_rev_eq_eigenvalues₀ _).symm
      _ = hAdj2.eigenvaluesInc _ := congrFun hinc_eq _
      _ = hAdj2.eigenvalues₀ _ := hAdj2.eigenvaluesInc_rev_eq_eigenvalues₀ _
      _ = _ := h1.trans h2
  have hne_adj : ∃ u v : Fin 28, G.Adj u v := by
    let u : Fin 28 := 0
    have hdeg_inst : @SimpleGraph.degree _ G u (Fintype.ofFinite _) = G.degree u := by
      convert rfl
    have hdeg : (G.neighborFinset u).card = 3 := by
      rw [card_neighborFinset_eq_degree, ← hdeg_inst]
      exact hreg3 u
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
    exact ⟨u, v, (mem_neighborFinset _ _ _).mp hv⟩
  obtain ⟨u₀, v₀, huv₀⟩ := hne_adj
  have huv₀_ne : u₀ ≠ v₀ := G.ne_of_adj huv₀
  let A : Matrix (Fin 28) (Fin 28) ℂ :=
    Matrix.of fun u v ↦
      if u = u₀ ∧ v = v₀ then Complex.I
      else if u = v₀ ∧ v = u₀ then -Complex.I
      else 0
  have hA : A.IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply]
    by_cases h1 : u = u₀ ∧ v = v₀
    · rcases h1 with ⟨rfl, rfl⟩
      simp [huv₀_ne, huv₀_ne.symm]
    · by_cases h2 : u = v₀ ∧ v = u₀
      · rcases h2 with ⟨rfl, rfl⟩
        simp [huv₀_ne, huv₀_ne.symm]
      · have h3 : ¬ (v = u₀ ∧ u = v₀) := fun h ↦ h2 ⟨h.2, h.1⟩
        have h4 : ¬ (v = v₀ ∧ u = u₀) := fun h ↦ h1 ⟨h.2, h.1⟩
        simp [h1, h2, h3, h4]
  have hA_ne : A ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 u₀) v₀
    simp [A] at hval
  have hA_mem : A ∈ G.hermitianWeightedAdjSet := by
    rw [mem_hermitianWeightedAdjSet_iff]
    refine ⟨hA, fun u ↦ ?_, fun u v huv hna ↦ ?_⟩
    · simp only [A, Matrix.of_apply]
      split_ifs with h1 h2
      · exact False.elim (huv₀_ne (h1.1.symm.trans h1.2))
      · exact False.elim (huv₀_ne (h2.2.symm.trans h2.1))
      · rfl
    · simp only [A, Matrix.of_apply]
      split_ifs with h1 h2
      · exact False.elim (hna (h1.1.symm ▸ h1.2.symm ▸ huv₀))
      · exact False.elim (hna (h2.1.symm ▸ h2.2.symm ▸ huv₀.symm))
      · rfl
  have hinert : (28 : ℝ) / 4 ≤ hA.nonnegInertia := by
    simpa [Fintype.card_fin] using girthFive_nonnegInertia_ge hgirth5 hA hA_mem
  refine ⟨G, hreg3, hgirth5, ?_, A, hA, hA_ne, hA_mem, hinert⟩
  dsimp only
  rw [hind_eq, hq_eq, hlmin_eq, hlmax_eq]
  simpa [hn28] using hratio

end Witness

end SimpleGraph

end Papers.arxiv_2312_04925
