module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.DependenceEquiv

/-!
# Permutohedral Walls and Base-Polytope Normal-Fan Characterization (`\label{dependenceequiv}`)

This module completes the normal-fan characterization (item (7)) of **Proposition
`\label{dependenceequiv}`** (lines 183–195) and the permutohedral-wall equation `\eqref{walls}`
(lines 51–55) from Chen (`arXiv:2303.06668`), building on the 6-way equivalence
`matroidCI_dep_tfae_six` and `euclideanBasePolytope` from `DependenceEquiv.lean`.

## Main declarations

- `permutohedralWall`, `permutohedralWall_def`, `mem_permutohedralWall_iff_chain`,
  `IsPermutohedralWall`, `isPermutohedralWall_def`: permutohedral walls `\eqref{walls}`.
- `IsNormalFanWall`, `isNormalFanWall_def`, `isNormalFanWall_iff_codim_one`:
  codimension-1 normal cones (walls) of the normal fan `𝒩(𝒫_M)`.
- `matroidCI_dep_tfae`: full 7-way `List.TFAE` equivalence (**Proposition
  `\label{dependenceequiv}`**).
- `unif_two_four_dep_witness`: concrete non-vacuity witness on `U_{2,4}`.

## Source correspondence

In `matroidci.tex`:
- Section 1 (lines 51–55): `permutohedralWall`, `IsPermutohedralWall` (`\eqref{walls}`).
- Section 2 (lines 183–195): `matroidCI_dep_tfae` (Proposition `\label{dependenceequiv}`,
  connecting items (1)–(6) in `DependenceEquiv.lean` with item (7)).
-/

@[expose] public section

open Set Matroid Convex
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2303_06668

section WallEquivalence

variable {α : Type*}

/-- The permutohedral wall in `EuclideanSpace ℝ α` associated to `(ij|K)` and linear orders `rK`
on `K` and `rL` on `Set.univ \ insert i (insert j K)` (`\eqref{walls}`, paper lines 52–55):
`x_{k_1} ≥ ⋯ ≥ x_{k_s} ≥ x_i = x_j ≥ x_{ℓ_1} ≥ ⋯ ≥ x_{ℓ_{n-s-2}}`. -/
def permutohedralWall (i j : α) (K : Set α)
    (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K))) :
    Set (EuclideanSpace ℝ α) :=
  {x | (∀ a b : K, @LE.le K rK.toLE a b → x b.1 ≤ x a.1) ∧
       (∀ a : K, x i ≤ x a.1) ∧ x i = x j ∧
       (∀ c : ↑(Set.univ \ insert i (insert j K)), x c.1 ≤ x j) ∧
       (∀ c d : ↑(Set.univ \ insert i (insert j K)), @LE.le _ rL.toLE c d → x d.1 ≤ x c.1)}

lemma permutohedralWall_def (i j : α) (K : Set α)
    (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K))) :
    permutohedralWall i j K rK rL =
      {x | (∀ a b : K, @LE.le K rK.toLE a b → x b.1 ≤ x a.1) ∧
           (∀ a : K, x i ≤ x a.1) ∧ x i = x j ∧
           (∀ c : ↑(Set.univ \ insert i (insert j K)), x c.1 ≤ x j) ∧
           (∀ c d : ↑(Set.univ \ insert i (insert j K)),
             @LE.le _ rL.toLE c d → x d.1 ≤ x c.1)} := rfl

/-- Equivalent indexed-chain formulation (`\eqref{walls}`, paper lines 52–55) via order-preserving
enumerations `Fin s ≃o K` and `Fin t ≃o Set.univ \ insert i (insert j K)`. -/
lemma mem_permutohedralWall_iff_chain {i j : α} {K : Set α}
    (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K)))
    {s t : ℕ} (kOrd : @OrderIso (Fin s) K _ rK.toLE)
    (lOrd : @OrderIso (Fin t) ↑(Set.univ \ insert i (insert j K)) _ rL.toLE)
    {x : EuclideanSpace ℝ α} :
    x ∈ permutohedralWall i j K rK rL ↔
      (∀ u v : Fin s, u ≤ v → x (kOrd v).1 ≤ x (kOrd u).1) ∧
      (∀ u : Fin s, x i ≤ x (kOrd u).1) ∧
      x i = x j ∧
      (∀ u : Fin t, x (lOrd u).1 ≤ x j) ∧
      (∀ u v : Fin t, u ≤ v → x (lOrd v).1 ≤ x (lOrd u).1) := by
  let _ : LinearOrder K := rK
  let _ : LinearOrder ↑(Set.univ \ insert i (insert j K)) := rL
  simp only [permutohedralWall_def, mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨fun u v huv ↦ h1 _ _ (kOrd.monotone huv), fun u ↦ h2 _, h3, fun u ↦ h4 _,
        fun u v huv ↦ h5 _ _ (lOrd.monotone huv)⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨fun a b hab ↦ ?_, fun a ↦ ?_, h3, fun c ↦ ?_, fun c d hcd ↦ ?_⟩⟩
  · simpa only [OrderIso.apply_symm_apply] using
      h1 (kOrd.symm a) (kOrd.symm b) (kOrd.symm.monotone hab)
  · simpa only [OrderIso.apply_symm_apply] using h2 (kOrd.symm a)
  · simpa only [OrderIso.apply_symm_apply] using h4 (lOrd.symm c)
  · simpa only [OrderIso.apply_symm_apply] using
      h5 (lOrd.symm c) (lOrd.symm d) (lOrd.symm.monotone hcd)

/-- `W` is a permutohedral wall associated to `(ij|K)` (`\eqref{walls}`). -/
def IsPermutohedralWall (i j : α) (K : Set α) (W : Set (EuclideanSpace ℝ α)) : Prop :=
  ∃ (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K))),
    W = permutohedralWall i j K rK rL

lemma isPermutohedralWall_def (i j : α) (K : Set α) (W : Set (EuclideanSpace ℝ α)) :
    IsPermutohedralWall i j K W =
      ∃ (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K))),
        W = permutohedralWall i j K rK rL := rfl

/-- `W` is a wall (codimension-1 normal cone, dual to an edge / 1-dimensional face) of the normal
fan `𝒩(P)` of a polytope `P ⊆ EuclideanSpace ℝ α`. -/
def IsNormalFanWall [Fintype α] (P W : Set (EuclideanSpace ℝ α)) : Prop :=
  ∃ F, IsFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1 ∧ W = normalCone P F

lemma isNormalFanWall_def [Fintype α] (P W : Set (EuclideanSpace ℝ α)) :
    IsNormalFanWall P W =
      (∃ F, IsFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1 ∧ W = normalCone P F) := rfl

/-- Codimension-1 characterization of `IsNormalFanWall` on a polytope `P ⊆ EuclideanSpace ℝ α`. -/
theorem isNormalFanWall_iff_codim_one [Fintype α] {P W : Set (EuclideanSpace ℝ α)}
    (hP : IsPolytope P) :
    IsNormalFanWall P W ↔
      ∃ F, IsFace P F ∧ F.Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (normalCone P F)) + 1 = Fintype.card α ∧
        W = normalCone P F := by
  rw [isNormalFanWall_def]
  refine exists_congr fun F ↦ and_congr_right fun hF ↦ ?_
  constructor
  · rintro ⟨hdim, rfl⟩
    have hFne : F.Nonempty := by_contra fun hemp ↦ by
      rw [not_nonempty_iff_eq_empty.mp hemp, vectorSpan_empty, finrank_bot] at hdim; omega
    have hsum := hP.finrank_vectorSpan_normalCone hF hFne
    rw [finrank_euclideanSpace, hdim] at hsum; exact ⟨hFne, hsum, rfl⟩
  · rintro ⟨hFne, hcodim, rfl⟩
    have hsum := hP.finrank_vectorSpan_normalCone hF hFne
    rw [finrank_euclideanSpace] at hsum; exact ⟨by omega, rfl⟩

private lemma inner_euclideanBaseIndicator [Fintype α] (B : Set α) (x : EuclideanSpace ℝ α) :
    ⟪euclideanBaseIndicator B, x⟫ = ∑ a : α, Set.indicator B (1 : α → ℝ) a * x a := by
  classical
  rw [euclideanBaseIndicator_def, WithLp.equiv_symm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma greedy_prefix_le_and_eq [Fintype α] {M : Matroid α} (hE : M.E = Set.univ)
    {n : ℕ} (σ : Fin n ≃ α) {B : Set α} (_hB : M.IsBase B)
    (hfx : ∀ m : Fin n, (B ∩ (σ '' {u : Fin n | u ≤ m})).ncard =
      M.rk (σ '' {u : Fin n | u ≤ m}))
    {x : EuclideanSpace ℝ α} (hx_anti : ∀ u v : Fin n, u ≤ v → x (σ v) ≤ x (σ u))
    {y : EuclideanSpace ℝ α} (hy : y ∈ euclideanBasePolytope M) :
    ⟪y, x⟫ ≤ ⟪euclideanBaseIndicator B, x⟫ ∧
      (⟪y, x⟫ = ⟪euclideanBaseIndicator B, x⟫ →
        ∀ (m : Fin n) (u_step : m.val + 1 < n),
          x (σ ⟨m.val + 1, u_step⟩) < x (σ m) →
          ∑ u ∈ Finset.univ.filter (· ≤ m), (WithLp.equiv 2 (α → ℝ) y) (σ u) =
            (M.rk (σ '' {u : Fin n | u ≤ m}) : ℝ)) := by
  classical
  cases n with
  | zero =>
    have h0 : ∀ z : EuclideanSpace ℝ α, ⟪z, x⟫ = 0 := fun z ↦ by
      have : IsEmpty α := σ.symm.isEmpty
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
    exact ⟨by rw [h0 y, h0], fun _ m ↦ Fin.elim0 m⟩
  | succ k =>
    let y₀ : α → ℝ := WithLp.equiv 2 (α → ℝ) y
    have hy₀ : y₀ ∈ M.basePolytope := mem_euclideanBasePolytope_iff.mp hy
    let b₀ : α → ℝ := Set.indicator B 1
    let P (m : Fin (k + 1)) : Finset α := (Finset.univ.filter (· ≤ m)).map σ.toEmbedding
    have hP_coe : ∀ m : Fin (k + 1), (P m : Set α) = σ '' {u : Fin (k + 1) | u ≤ m} := fun m ↦ by
      ext a; simp [P]
    have hP_last : P (Fin.last k) = Finset.univ := by
      ext a; simp only [P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, iff_true]
      exact ⟨σ.symm a, Fin.le_last _, σ.apply_symm_apply a⟩
    have hsum_y_le : ∀ m : Fin (k + 1), ∑ a ∈ P m, y₀ a ≤ (M.rk (P m : Set α) : ℝ) :=
      fun m ↦ sum_subset_le_rk_of_mem_basePolytope (P m) hy₀
    have hsum_b_eq : ∀ m : Fin (k + 1), ∑ a ∈ P m, b₀ a = (M.rk (P m : Set α) : ℝ) := fun m ↦ by
      rw [sum_indicator_eq_ncard_inter, hP_coe, hfx m]
    have hsum_y_last : ∑ a ∈ P (Fin.last k), y₀ a = (M.rk (P (Fin.last k) : Set α) : ℝ) := by
      rw [hP_last, sum_eq_rank_of_mem_basePolytope hy₀, Finset.coe_univ, ← hE, rk_ground]
    let d (m : Fin (k + 1)) : ℝ := (∑ a ∈ P m, b₀ a) - (∑ a ∈ P m, y₀ a)
    have hd_nonneg : ∀ m, 0 ≤ d m := fun m ↦ by linarith [hsum_y_le m, hsum_b_eq m]
    have hd_last : d (Fin.last k) = 0 := by simp [d, hsum_b_eq, hsum_y_last]
    let w (m : Fin k) : ℝ := x (σ m.castSucc) - x (σ m.succ)
    have hw_nonneg : ∀ m : Fin k, 0 ≤ w m := fun m ↦
      sub_nonneg.mpr (hx_anti m.castSucc m.succ (Fin.castSucc_le_succ m))
    have htelescope : ⟪euclideanBaseIndicator B, x⟫ - ⟪y, x⟫ =
        ∑ m : Fin k, w m * d m.castSucc := by
      have hinner_diff : ⟪euclideanBaseIndicator B, x⟫ - ⟪y, x⟫ =
          ∑ u : Fin (k + 1), (b₀ (σ u) - y₀ (σ u)) * x (σ u) := by
        rw [inner_euclideanBaseIndicator, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Pi.star_apply, y₀, WithLp.equiv_apply,
          ← Finset.sum_sub_distrib]
        rw [← Equiv.sum_comp σ]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hinner_diff]
      have hpref : ∀ r : Fin (k + 1),
          ∑ u ∈ Finset.univ.filter (· ≤ r), (b₀ (σ u) - y₀ (σ u)) = d r := fun r ↦ by
        simp only [d, P, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_sub_distrib]
      have habp : ∀ n' : ℕ, ∀ (g c : Fin (n' + 1) → ℝ),
          ∑ u : Fin (n' + 1), g u * c u =
            (∑ m : Fin n', (c m.castSucc - c m.succ) *
              (∑ u ∈ Finset.univ.filter (· ≤ m.castSucc), g u)) +
            c (Fin.last n') * (∑ u : Fin (n' + 1), g u) := by
        intro n'; induction n' with
        | zero => intro g c; simp [mul_comm]
        | succ n' ih =>
          intro g c
          have hflt1 : ∀ m : Fin n',
              (∑ u ∈ Finset.univ.filter (· ≤ m.castSucc), g u.castSucc) =
                ∑ u ∈ Finset.univ.filter (· ≤ m.castSucc.castSucc), g u := fun m ↦ by
            refine Finset.sum_bij (fun u _ ↦ u.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
              exact Fin.castSucc_le_castSucc_iff.mpr hu
            · intro u₁ _ u₂ _ h; exact Fin.castSucc_inj.mp h
            · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact ⟨⟨v.val, lt_of_le_of_lt hv (Fin.castSucc_lt_last _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hv⟩, rfl⟩
          have hflt2 : (∑ u : Fin (n' + 1), g u.castSucc) =
              ∑ u ∈ Finset.univ.filter (· ≤ (Fin.last n').castSucc), g u := by
            refine Finset.sum_bij (fun u _ ↦ u.castSucc) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last u)
            · intro u₁ _ u₂ _ h; exact Fin.castSucc_inj.mp h
            · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact ⟨⟨v.val, lt_of_le_of_lt hv (Fin.castSucc_lt_last _)⟩, Finset.mem_univ _, rfl⟩
          have hstep := ih (fun u ↦ g u.castSucc) (fun u ↦ c u.castSucc)
          simp_rw [hflt1, hflt2] at hstep
          rw [Fin.sum_univ_castSucc (n := n' + 1), hstep,
            Fin.sum_univ_castSucc (n := n'), Fin.sum_univ_castSucc (f := g), hflt2]
          simp only [Fin.succ_castSucc, Fin.succ_last]; ring
      rw [habp k (fun u ↦ b₀ (σ u) - y₀ (σ u)) (fun u ↦ x (σ u))]
      have hlast_sum : ∑ u : Fin (k + 1), (b₀ (σ u) - y₀ (σ u)) = d (Fin.last k) := by
        rw [← hpref (Fin.last k)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext u; simp [Fin.le_last]
      rw [hlast_sum, hd_last, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [hpref m.castSucc]
    refine ⟨by
      have hnn : 0 ≤ ∑ m : Fin k, w m * d m.castSucc :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw_nonneg m) (hd_nonneg m.castSucc)
      linarith, fun heq m hm hlt ↦ ?_⟩
    have hsum0 : ∑ r : Fin k, w r * d r.castSucc = 0 := by linarith
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ ↦ mul_nonneg (hw_nonneg r) (hd_nonneg r.castSucc))).mp hsum0
    let r : Fin k := ⟨m.val, Nat.lt_of_succ_lt_succ hm⟩
    have hwr : 0 < w r := by
      have hc : r.castSucc = m := Fin.ext rfl
      have hs : r.succ = ⟨m.val + 1, hm⟩ := Fin.ext rfl
      dsimp only [w]; rw [hc, hs]; linarith
    have hdr : d r.castSucc = 0 :=
      (mul_eq_zero.mp (hall0 r (Finset.mem_univ r))).resolve_left hwr.ne'
    have hc : r.castSucc = m := Fin.ext rfl
    rw [hc] at hdr
    have hyP : ∑ u ∈ Finset.univ.filter (· ≤ m), y₀ (σ u) = ∑ a ∈ P m, y₀ a := by simp [P]
    rw [hyP, ← hP_coe, ← hsum_b_eq m]
    dsimp only [d] at hdr; exact (sub_eq_zero.mp hdr).symm

private lemma greedyChainSet_props {M : Matroid α} (hE : M.E = Set.univ)
    {n : ℕ} (σ : Fin n → α) (hσ : Function.Injective σ) {s₀ : ℕ} {I₀ : Set α}
    (hI₀ : M.IsBasis I₀ (σ '' {u : Fin n | u.val < s₀})) :
    ∃ B : Set α, M.Indep B ∧ B ⊆ Set.range σ ∧
      (∀ a ∈ B, a ∈ σ '' {u : Fin n | u.val < s₀} → a ∈ I₀) ∧
      I₀ ⊆ B ∧
      ∀ k ≤ n, s₀ ≤ k → M.IsBasis (B ∩ (σ '' {u : Fin n | u.val < k}))
        (σ '' {u : Fin n | u.val < k}) := by
  have step : ∀ t : ℕ, s₀ + t ≤ n →
      ∃ B : Set α, M.IsBasis B (σ '' {u : Fin n | u.val < s₀ + t}) ∧
        B ∩ (σ '' {u : Fin n | u.val < s₀}) = I₀ ∧
        ∀ k ≤ s₀ + t, s₀ ≤ k → M.IsBasis (B ∩ (σ '' {u : Fin n | u.val < k}))
          (σ '' {u : Fin n | u.val < k}) := by
    intro t; induction t with
    | zero =>
      intro _
      exact ⟨I₀, by simpa using hI₀, inter_eq_self_of_subset_left hI₀.subset, fun k hk1 hk2 ↦ by
        obtain rfl : k = s₀ := by omega
        simpa [inter_eq_self_of_subset_left hI₀.subset] using hI₀⟩
    | succ t ih =>
      intro htn
      obtain ⟨B, hB, hBI₀, hBk⟩ := ih (Nat.le_of_succ_le htn)
      let idx : Fin n := ⟨s₀ + t, htn⟩
      have hset : σ '' {u : Fin n | u.val < s₀ + (t + 1)} =
          insert (σ idx) (σ '' {u : Fin n | u.val < s₀ + t}) := by
        ext a; simp only [mem_image, mem_ofPred_eq, mem_insert_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : u.val < (s₀ + t) + 1) with hlt | heq
          · exact Or.inr ⟨u, hlt, rfl⟩
          · exact Or.inl (congrArg σ (Fin.ext heq))
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact ⟨idx, by simp [idx], rfl⟩
          · exact ⟨u, by omega, rfl⟩
      have hnot_prev : σ idx ∉ σ '' {u : Fin n | u.val < s₀ + t} := by
        rintro ⟨u, hu, heq⟩; exact absurd (Fin.ext_iff.mp (hσ heq)) (Nat.ne_of_lt hu)
      by_cases hcl : σ idx ∈ M.closure B
      · have hB_next : M.IsBasis B (σ '' {u : Fin n | u.val < s₀ + (t + 1)}) := by
          rw [hset]; refine isBasis_iff_indep_closure.mpr ⟨hB.indep, ?_,
            hB.subset.trans (subset_insert _ _)⟩
          rintro a (rfl | ha); exacts [hcl, hB.subset_closure ha]
        refine ⟨B, hB_next, hBI₀, fun k hk1 hk2 ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk1) with hlt | heq
        · exact hBk k (Nat.le_of_lt_succ hlt) hk2
        · obtain rfl : k = s₀ + (t + 1) := heq
          rwa [inter_eq_self_of_subset_left hB_next.subset]
      · have hBins : M.IsBasis (insert (σ idx) B) (σ '' {u : Fin n | u.val < s₀ + (t + 1)}) := by
          rw [hset]; exact hB.insert_isBasis_insert_of_notMem_closure hcl (hE ▸ trivial)
        have hinter_prev : ∀ k ≤ s₀ + t,
            insert (σ idx) B ∩ (σ '' {u : Fin n | u.val < k}) =
              B ∩ (σ '' {u : Fin n | u.val < k}) := fun k hk ↦ by
          ext a; simp only [mem_inter_iff, mem_insert_iff]
          refine ⟨fun ⟨ha1, ha2⟩ ↦ ⟨ha1.resolve_left fun h ↦ ?_, ha2⟩,
            fun ⟨ha1, ha2⟩ ↦ ⟨Or.inr ha1, ha2⟩⟩
          obtain ⟨u, hu, rfl⟩ := ha2; exact hnot_prev ⟨u, lt_of_lt_of_le hu hk, h⟩
        refine ⟨insert (σ idx) B, hBins, ?_, fun k hk1 hk2 ↦ ?_⟩
        · rw [hinter_prev s₀ (Nat.le_add_right s₀ t), hBI₀]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk1) with hlt | heq
          · rw [hinter_prev k (Nat.le_of_lt_succ hlt)]; exact hBk k (Nat.le_of_lt_succ hlt) hk2
          · obtain rfl : k = s₀ + (t + 1) := heq
            rwa [inter_eq_self_of_subset_left hBins.subset]
  by_cases hs₀n : s₀ ≤ n
  · obtain ⟨B, hB, hBI₀, hBk⟩ := step (n - s₀) (Nat.add_sub_cancel' hs₀n).le
    have hrng : σ '' {u : Fin n | u.val < n} = Set.range σ := by ext a; simp [Fin.is_lt]
    rw [show s₀ + (n - s₀) = n from Nat.add_sub_cancel' hs₀n, hrng] at hB
    exact ⟨B, hB.indep, hB.subset, fun a haB ha0 ↦ hBI₀ ▸ ⟨haB, ha0⟩,
      fun a haI ↦ (hBI₀ ▸ haI).1, fun k hk1 hk2 ↦
        hBk k (hk1.trans (Nat.add_sub_cancel' hs₀n).ge) hk2⟩
  · have hrng : σ '' {u : Fin n | u.val < s₀} = Set.range σ := by
      ext a; simp only [mem_image, mem_ofPred_eq, mem_range]
      exact ⟨fun ⟨u, _, h⟩ ↦ ⟨u, h⟩, fun ⟨u, h⟩ ↦ ⟨u, lt_of_lt_of_le u.is_lt (by omega), h⟩⟩
    exact ⟨I₀, hI₀.indep, hrng ▸ hI₀.subset, fun _ h _ ↦ h, Subset.rfl,
      fun _ _ _ ↦ (by omega : False).elim⟩

private noncomputable def wallChainFun {α : Type*} {s t : ℕ}
    (kOrd : Fin s → α) (lOrd : Fin t → α) (i j : α) (u : Fin (s + 2 + t)) : α :=
  if h1 : u.val < s then kOrd ⟨u.val, h1⟩
  else if h2 : u.val = s then i
  else if h3 : u.val = s + 1 then j
  else lOrd ⟨u.val - (s + 2), by have hu : u.val < s + 2 + t := u.is_lt; omega⟩

private lemma wall_chain_equiv [Finite α] {i j : α} {K : Set α}
    (hij : i ≠ j) (hiK : i ∉ K) (hjK : j ∉ K)
    (rK : LinearOrder K) (rL : LinearOrder ↑(Set.univ \ insert i (insert j K))) :
    ∃ (n s : ℕ) (hs2 : s + 2 ≤ n) (σ : Fin n ≃ α),
      (σ '' {u : Fin n | u.val < s} = K) ∧
      σ ⟨s, by omega⟩ = i ∧ σ ⟨s + 1, by omega⟩ = j ∧
      (∀ x : EuclideanSpace ℝ α, x ∈ permutohedralWall i j K rK rL ↔
        x (σ ⟨s, by omega⟩) = x (σ ⟨s + 1, by omega⟩) ∧
          ∀ u v : Fin n, u ≤ v → x (σ v) ≤ x (σ u)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : LinearOrder K := rK
  let _ : LinearOrder ↑(Set.univ \ insert i (insert j K)) := rL
  let _ : Fintype K := Fintype.ofFinite K
  let L : Set α := Set.univ \ insert i (insert j K)
  let _ : Fintype L := Fintype.ofFinite L
  let s := Fintype.card K; let t := Fintype.card L
  let kOrd : Fin s ≃o K := Fintype.orderIsoFinOfCardEq K rfl
  let lOrd : Fin t ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  let n := s + 2 + t
  have hs2 : s + 2 ≤ n := Nat.le_add_right _ _
  have hs_lt : s < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hs2
  have hs1_lt : s + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs2
  let f : Fin n → α := wallChainFun (fun u ↦ (kOrd u).1) (fun u ↦ (lOrd u).1) i j
  have hf_k : ∀ (u : Fin n) (h : u.val < s), f u = (kOrd ⟨u.val, h⟩).1 := fun u h ↦ by
    dsimp [f, wallChainFun]; rw [dite_eq_left_of_eq_true (eq_true h)]
  have hf_i : ∀ (u : Fin n), u.val = s → f u = i := fun u h ↦ by
    dsimp [f, wallChainFun]; split_ifs <;> first | rfl | omega
  have hf_j : ∀ (u : Fin n), u.val = s + 1 → f u = j := fun u h ↦ by
    dsimp [f, wallChainFun]; split_ifs <;> first | rfl | omega
  have hf_l : ∀ (u : Fin n) (h : s + 2 ≤ u.val),
      f u = (lOrd ⟨u.val - (s + 2), by have hu : u.val < n := u.is_lt; dsimp [n] at hu; omega⟩).1 :=
    fun u h ↦ by
      dsimp [f, wallChainFun]; split_ifs <;> first | rfl | omega
  have hf_mem : ∀ u : Fin n,
      (u.val < s → f u ∈ K) ∧ (u.val = s → f u = i) ∧
        (u.val = s + 1 → f u = j) ∧ (s + 2 ≤ u.val → f u ∈ L) := fun u ↦
    ⟨fun h ↦ (hf_k u h) ▸ (kOrd _).2, hf_i u, hf_j u, fun h ↦ (hf_l u h) ▸ (lOrd _).2⟩
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    rcases lt_trichotomy u.val s with hu1 | hu2 | hu2' <;>
      rcases lt_trichotomy v.val s with hv1 | hv2 | hv2'
    · rw [hf_k u hu1, hf_k v hv1] at huv
      have heq := kOrd.injective (Subtype.ext huv)
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · rw [hf_k u hu1, hf_i v hv2] at huv; exact (hiK (huv ▸ (kOrd _).2)).elim
    · rcases eq_or_ne v.val (s + 1) with hv3 | hv3
      · rw [hf_k u hu1, hf_j v hv3] at huv; exact (hjK (huv ▸ (kOrd _).2)).elim
      · have hvL := (hf_mem v).2.2.2 (by omega)
        exact (hvL.2 (Or.inr (Or.inr (huv ▸ (hf_mem u).1 hu1)))).elim
    · rw [hf_i u hu2, hf_k v hv1] at huv; exact (hiK (huv.symm ▸ (kOrd _).2)).elim
    · exact Fin.ext (hu2.trans hv2.symm)
    · rcases eq_or_ne v.val (s + 1) with hv3 | hv3
      · rw [hf_i u hu2, hf_j v hv3] at huv; exact (hij huv).elim
      · have hvL := (hf_mem v).2.2.2 (by omega)
        exact (hvL.2 (Or.inl (huv.symm.trans (hf_i u hu2)))).elim
    · rcases eq_or_ne u.val (s + 1) with hu3 | hu3
      · rw [hf_j u hu3, hf_k v hv1] at huv; exact (hjK (huv.symm ▸ (kOrd _).2)).elim
      · have huL := (hf_mem u).2.2.2 (by omega)
        exact (huL.2 (Or.inr (Or.inr ((huv.trans (hf_k v hv1)) ▸ (kOrd _).2)))).elim
    · rcases eq_or_ne u.val (s + 1) with hu3 | hu3
      · rw [hf_j u hu3, hf_i v hv2] at huv; exact (hij huv.symm).elim
      · have huL := (hf_mem u).2.2.2 (by omega)
        exact (huL.2 (Or.inl (huv.trans (hf_i v hv2)))).elim
    · rcases eq_or_ne u.val (s + 1) with hu3 | hu3 <;>
        rcases eq_or_ne v.val (s + 1) with hv3 | hv3
      · exact Fin.ext (hu3.trans hv3.symm)
      · have hvL := (hf_mem v).2.2.2 (by omega)
        exact (hvL.2 (Or.inr (Or.inl (huv.symm.trans (hf_j u hu3))))).elim
      · have huL := (hf_mem u).2.2.2 (by omega)
        exact (huL.2 (Or.inr (Or.inl (huv.trans (hf_j v hv3))))).elim
      · rw [hf_l u (by omega), hf_l v (by omega)] at huv
        have heq := lOrd.injective (Subtype.ext huv)
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
  have hf_surj : Function.Surjective f := fun a ↦ by
    by_cases haK : a ∈ K
    · let u := kOrd.symm ⟨a, haK⟩
      exact ⟨⟨u.val, lt_trans u.is_lt hs_lt⟩, by rw [hf_k _ u.is_lt]; simp [u]⟩
    · by_cases hai : a = i
      · exact ⟨⟨s, hs_lt⟩, by rw [hf_i _ rfl, hai]⟩
      · by_cases haj : a = j
        · exact ⟨⟨s + 1, hs1_lt⟩, by rw [hf_j _ rfl, haj]⟩
        · have haL : a ∈ L := ⟨trivial, fun h ↦ h.elim hai fun h' ↦ h'.elim haj haK⟩
          let u := lOrd.symm ⟨a, haL⟩; have hu : u.val < t := u.is_lt
          refine ⟨⟨s + 2 + u.val, by dsimp [n]; omega⟩, ?_⟩
          rw [hf_l _ (by dsimp; omega)]; simp [u]
  let σ : Fin n ≃ α := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hσ : ∀ u, σ u = f u := fun _ ↦ rfl
  have hfi : f ⟨s, hs_lt⟩ = i := hf_i _ rfl
  have hfj : f ⟨s + 1, hs1_lt⟩ = j := hf_j _ rfl
  refine ⟨n, s, hs2, σ, ?_, by simp [hσ, hfi], by simp [hσ, hfj], fun x ↦ ?_⟩
  · ext a; simp only [mem_image, mem_ofPred_eq, hσ]
    exact ⟨fun ⟨u, hu, hfa⟩ ↦ hfa ▸ (hf_mem u).1 hu, fun haK ↦ let u := kOrd.symm ⟨a, haK⟩;
      ⟨⟨u.val, lt_trans u.is_lt hs_lt⟩, u.is_lt, by rw [hf_k _ u.is_lt]; simp [u]⟩⟩
  · rw [mem_permutohedralWall_iff_chain rK rL kOrd lOrd]; simp only [hσ, hfi, hfj]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; refine ⟨h3, fun u v huv ↦ ?_⟩
      have hle : u.val ≤ v.val := huv
      by_cases hu1 : u.val < s <;> by_cases hv1 : v.val < s
      · rw [hf_k u hu1, hf_k v hv1]; exact h1 _ _ huv
      · rw [hf_k u hu1]
        rcases eq_or_ne v.val s with hv2 | hv2
        · rw [hf_i v hv2]; exact h2 _
        · rcases eq_or_ne v.val (s + 1) with hv3 | hv3
          · rw [hf_j v hv3]; exact h3 ▸ h2 _
          · rw [hf_l v (by omega)]; exact (h4 _).trans (h3 ▸ h2 _)
      · omega
      · rcases eq_or_ne u.val s with hu2 | hu2
        · rw [hf_i u hu2]
          rcases eq_or_ne v.val s with hv2 | hv2
          · rw [hf_i v hv2]
          · rcases eq_or_ne v.val (s + 1) with hv3 | hv3
            · rw [hf_j v hv3]; exact h3.symm.le
            · rw [hf_l v (by omega)]; exact (h4 _).trans h3.symm.le
        · rcases eq_or_ne u.val (s + 1) with hu3 | hu3
          · rw [hf_j u hu3]
            rcases eq_or_ne v.val (s + 1) with hv3 | hv3
            · rw [hf_j v hv3]
            · rw [hf_l v (by omega)]; exact h4 _
          · rw [hf_l u (by omega), hf_l v (by omega)]
            exact h5 _ _ (Fin.le_def.mpr (by dsimp; omega))
    · rintro ⟨h3, hanti⟩; refine ⟨fun u v huv ↦ ?_, fun u ↦ ?_, h3, fun u ↦ ?_, fun u v huv ↦ ?_⟩
      · have h := hanti ⟨u.val, lt_trans u.is_lt hs_lt⟩ ⟨v.val, lt_trans v.is_lt hs_lt⟩
          (Fin.le_def.mpr huv)
        rwa [hf_k ⟨u.val, _⟩ u.is_lt, hf_k ⟨v.val, _⟩ v.is_lt] at h
      · have h := hanti ⟨u.val, lt_trans u.is_lt hs_lt⟩ ⟨s, hs_lt⟩
          (Fin.le_def.mpr (le_of_lt u.is_lt))
        rwa [hf_k ⟨u.val, _⟩ u.is_lt, hfi] at h
      · have h := hanti ⟨s + 1, hs1_lt⟩ ⟨s + 2 + u.val, by dsimp [n]; omega⟩
          (Fin.le_def.mpr (by dsimp; omega))
        rw [hfj, hf_l _ (by dsimp; omega)] at h; simpa using h
      · have hle_uv : u.val ≤ v.val := huv
        have h := hanti ⟨s + 2 + u.val, by dsimp [n]; omega⟩
          ⟨s + 2 + v.val, by dsimp [n]; omega⟩ (Fin.le_def.mpr (by dsimp; omega))
        rw [hf_l _ (by dsimp; omega), hf_l _ (by dsimp; omega)] at h; simpa using h

private lemma basePolytope_extremePoints_subset_indicators (M : Matroid α) :
    (euclideanBasePolytope M).extremePoints ℝ ⊆
      {y | ∃ B, M.IsBase B ∧ y = euclideanBaseIndicator B} := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap
  have hP_eq : euclideanBasePolytope M =
      convexHull ℝ ((fun B : Set α ↦ euclideanBaseIndicator B) '' {B | M.IsBase B}) := by
    rw [euclideanBasePolytope_def, basePolytope_def]
    change e '' convexHull ℝ _ = _; rw [LinearMap.image_convexHull, image_image]; rfl
  intro y hy; rw [hP_eq] at hy
  obtain ⟨B, hB, rfl⟩ := extremePoints_convexHull_subset hy; exact ⟨B, hB, rfl⟩

private def wallInteriorVec {n : ℕ} (s : ℕ) (σ : Fin n ≃ α) :
    EuclideanSpace ℝ α :=
  (WithLp.equiv 2 (α → ℝ)).symm fun a ↦
    let u := σ.symm a
    if u.val < s then -(u.val : ℝ)
    else if u.val ≤ s + 1 then -(s : ℝ) else -((u.val - 1 : ℕ) : ℝ)

private lemma wallInteriorVec_apply {n : ℕ} (s : ℕ) (σ : Fin n ≃ α) (u : Fin n) :
    wallInteriorVec s σ (σ u) = if u.val < s then -(u.val : ℝ)
      else if u.val ≤ s + 1 then -(s : ℝ) else -((u.val - 1 : ℕ) : ℝ) := by
  simp [wallInteriorVec, WithLp.equiv_symm_apply]

private lemma wallInteriorVec_anti {n : ℕ} (s : ℕ) (σ : Fin n ≃ α) (u v : Fin n)
    (huv : u ≤ v) : wallInteriorVec s σ (σ v) ≤ wallInteriorVec s σ (σ u) := by
  rw [wallInteriorVec_apply, wallInteriorVec_apply]; have hle : u.val ≤ v.val := huv
  split_ifs <;> first | exact le_rfl | omega | exact neg_le_neg (Nat.cast_le.mpr (by omega))

private lemma wallInteriorVec_strict {n : ℕ} (s : ℕ) (σ : Fin n ≃ α)
    (m : Fin n) (hms : m.val ≠ s) (hlast : m.val + 1 < n) :
    wallInteriorVec s σ (σ ⟨m.val + 1, hlast⟩) < wallInteriorVec s σ (σ m) := by
  rw [wallInteriorVec_apply, wallInteriorVec_apply]; dsimp only
  split_ifs <;> first | omega | exact neg_lt_neg (Nat.cast_lt.mpr (by omega))

private lemma prefix_lt_s2_eq {n s : ℕ} (hs2 : s + 2 ≤ n) (σ : Fin n ≃ α) {i j : α} {K : Set α}
    (hσK : σ '' {u : Fin n | u.val < s} = K)
    (hσi : σ ⟨s, by omega⟩ = i) (hσj : σ ⟨s + 1, by omega⟩ = j) :
    σ '' {u : Fin n | u.val < s + 2} = insert i (insert j K) := by
  ext a; simp only [mem_image, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u.val < s + 2 := hu
    rcases eq_or_ne u.val (s + 1) with h1 | h1
    · exact Or.inr (Or.inl ((congrArg σ (Fin.ext h1)).trans hσj))
    · rcases eq_or_ne u.val s with h0 | h0
      · exact Or.inl ((congrArg σ (Fin.ext h0)).trans hσi)
      · exact Or.inr (Or.inr (hσK ▸ ⟨u, Nat.lt_of_le_of_ne (by omega) h0, rfl⟩))
  · rintro (rfl | rfl | haK)
    · exact ⟨⟨s, by omega⟩, by change s < s + 2; omega, hσi⟩
    · exact ⟨⟨s + 1, by omega⟩, by change s + 1 < s + 2; omega, hσj⟩
    · rw [← hσK] at haK; obtain ⟨u, hu, rfl⟩ := haK
      have hu' : u.val < s := hu; exact ⟨u, Nat.lt_trans hu' (by omega), rfl⟩

private lemma max_prefix_card_of_mem_supp [Fintype α] {M : Matroid α} (hE : M.E = Set.univ)
    {n s : ℕ} (σ : Fin n ≃ α) {B₀ B : Set α} (hB₀ : M.IsBase B₀) (hB : M.IsBase B)
    (hB₀_fx : ∀ m : Fin n, (B₀ ∩ (σ '' {u : Fin n | u ≤ m})).ncard =
      M.rk (σ '' {u : Fin n | u ≤ m}))
    (hle : ⟪euclideanBaseIndicator B₀, wallInteriorVec s σ⟫ ≤
      ⟪euclideanBaseIndicator B, wallInteriorVec s σ⟫) :
    ∀ m : Fin n, m.val ≠ s →
      (B ∩ (σ '' {u : Fin n | u ≤ m})).ncard = M.rk (σ '' {u : Fin n | u ≤ m}) := by
  classical
  have hmax := greedy_prefix_le_and_eq hE σ hB₀ hB₀_fx (wallInteriorVec_anti s σ)
    (euclideanBaseIndicator_mem hB)
  have heq : ⟪euclideanBaseIndicator B, wallInteriorVec s σ⟫ =
      ⟪euclideanBaseIndicator B₀, wallInteriorVec s σ⟫ := le_antisymm hmax.1 hle
  intro m hms
  by_cases hlast : m.val + 1 < n
  · have hsum_eq := hmax.2 heq m hlast (wallInteriorVec_strict s σ m hms hlast)
    have hsum_ind : ∑ u ∈ Finset.univ.filter (· ≤ m),
        (WithLp.equiv 2 (α → ℝ) (euclideanBaseIndicator B)) (σ u) =
          ((B ∩ (σ '' {u : Fin n | u ≤ m})).ncard : ℝ) := by
      have hmap : ∑ u ∈ Finset.univ.filter (· ≤ m), Set.indicator B (1 : α → ℝ) (σ u) =
          ∑ a ∈ (Finset.univ.filter (· ≤ m)).map σ.toEmbedding,
            Set.indicator B (1 : α → ℝ) a := by simp
      simp only [euclideanBaseIndicator_def, Equiv.apply_symm_apply]
      rw [hmap, sum_indicator_eq_ncard_inter]; congr 2; ext a; simp
    rw [hsum_ind] at hsum_eq; exact_mod_cast hsum_eq
  · have hset_univ : σ '' {u : Fin n | u ≤ m} = Set.univ := by
      ext a; simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨σ.symm a, Fin.le_def.mpr (by have := (σ.symm a).is_lt; omega), σ.apply_symm_apply a⟩
    rw [hset_univ, inter_univ, hB.ncard_eq_rank, ← hE, rk_ground]

private lemma mem_iff_of_prefix_rk {M : Matroid α} {n s : ℕ} (σ : Fin n ≃ α) {B₁ B₂ : Set α}
    (h1 : ∀ m : Fin n, m.val ≠ s →
      (B₁ ∩ (σ '' {u : Fin n | u ≤ m})).ncard = M.rk (σ '' {u : Fin n | u ≤ m}))
    (h2 : ∀ m : Fin n, m.val ≠ s →
      (B₂ ∩ (σ '' {u : Fin n | u ≤ m})).ncard = M.rk (σ '' {u : Fin n | u ≤ m}))
    {u : Fin n} (hus : u.val ≠ s) (hus1 : u.val ≠ s + 1) : σ u ∈ B₁ ↔ σ u ∈ B₂ := by
  classical
  have hstep : ∀ {B : Set α},
      (∀ m : Fin n, m.val ≠ s → (B ∩ (σ '' {v : Fin n | v ≤ m})).ncard =
        M.rk (σ '' {v : Fin n | v ≤ m})) →
      (if σ u ∈ B then 1 else 0) =
        M.rk (σ '' {v : Fin n | v ≤ u}) - M.rk (σ '' {v : Fin n | v < u}) := by
    intro B hfx
    have hc_le := hfx u hus
    have hnot_lt : σ u ∉ B ∩ (σ '' {v : Fin n | v < u}) := by
      rintro ⟨_, v, hv, heq⟩; exact (Fin.lt_def.mp hv).ne (Fin.ext_iff.mp (σ.injective heq))
    have hset_ins : σ '' {v : Fin n | v ≤ u} = insert (σ u) (σ '' {v : Fin n | v < u}) := by
      ext a; simp only [mem_image, mem_ofPred_eq, mem_insert_iff, Fin.le_def, Fin.lt_def]
      refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨u, le_rfl, h.symm⟩)
        fun ⟨v, hv, h⟩ ↦ ⟨v, le_of_lt hv, h⟩⟩
      rcases eq_or_lt_of_le hv with heq | hlt
      · exact Or.inl (h ▸ congrArg σ (Fin.ext heq))
      · exact Or.inr ⟨v, hlt, h⟩
    have hc_lt : (B ∩ (σ '' {v : Fin n | v < u})).ncard = M.rk (σ '' {v : Fin n | v < u}) := by
      by_cases hu0 : u.val = 0
      · have h_lt : σ '' {v : Fin n | v < u} = ∅ := by ext a; simp [Fin.lt_def, hu0]
        rw [h_lt, inter_empty, ncard_empty, rk_empty]
      · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
        let u' : Fin n := ⟨u.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) u.is_lt⟩
        have hset_lt : σ '' {v : Fin n | v ≤ u'} = σ '' {v : Fin n | v < u} := by
          ext a; simp only [mem_image, mem_ofPred_eq, Fin.le_def, Fin.lt_def, u']
          exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, by omega, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨v, by omega, h⟩⟩
        exact hset_lt ▸ hfx u' (by
          change u.val - 1 ≠ s
          intro h_eq; apply hus1; omega)
    by_cases hmB : σ u ∈ B
    · have hins : B ∩ insert (σ u) (σ '' {v : Fin n | v < u}) =
          insert (σ u) (B ∩ (σ '' {v : Fin n | v < u})) := by
        ext a; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h ↦ Or.inr ⟨h1, h⟩),
          fun h ↦ h.elim (fun h ↦ ⟨h ▸ hmB, Or.inl h⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
      rw [hset_ins, hins, ncard_insert_of_notMem hnot_lt (Set.toFinite _), hc_lt] at hc_le
      have hrk : M.rk (σ '' {v : Fin n | v ≤ u}) = M.rk (σ '' {v : Fin n | v < u}) + 1 := by
        rw [hset_ins, ← hc_le]
      simp [hmB, hrk]
    · have hins : B ∩ insert (σ u) (σ '' {v : Fin n | v < u}) =
          B ∩ (σ '' {v : Fin n | v < u}) := by
        ext a; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left fun h ↦ hmB (h ▸ h1)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩
      rw [hset_ins, hins, hc_lt] at hc_le
      have hrk : M.rk (σ '' {v : Fin n | v ≤ u}) = M.rk (σ '' {v : Fin n | v < u}) := by
        rw [hset_ins, ← hc_le]
      simp [hmB, hrk]
  have e1 := hstep h1; have e2 := hstep h2
  by_cases ha : σ u ∈ B₁ <;> by_cases hb : σ u ∈ B₂ <;> simp [ha, hb] at e1 e2 ⊢ <;> omega

private lemma isBasis_of_ncard_eq_rk {M : Matroid α} {I X : Set α} (hI : M.Indep I)
    (hIX : I ⊆ X) (hXE : X ⊆ M.E) (hcard : M.rk X = I.ncard)
    (hfin : ∀ J, M.IsBasis J X → J.Finite) : M.IsBasis I X := by
  obtain ⟨J, hJ⟩ := hI.subset_isBasis_of_subset hIX hXE
  exact (eq_of_subset_of_ncard_le hJ.2 (by rw [← hJ.1.rk_eq_ncard, hcard])
    (hfin J hJ.1)) ▸ hJ.1

private lemma greedy_base_prefix {M : Matroid α} (hE : M.E = Set.univ) {n : ℕ} (σ : Fin n ≃ α) :
    ∃ B₀ : Set α, M.IsBase B₀ ∧
      ∀ m : Fin n, (B₀ ∩ (σ '' {u : Fin n | u ≤ m})).ncard =
        M.rk (σ '' {u : Fin n | u ≤ m}) := by
  obtain ⟨B₀, _, _, _, _, hpref⟩ := greedyChainSet_props hE σ σ.injective (s₀ := 0) (I₀ := ∅)
    (by have hemp : σ '' {u : Fin n | u.val < 0} = ∅ := by ext a; simp
        rw [hemp]; exact M.empty_indep.isBasis_self)
  refine ⟨B₀, ?_, fun m ↦ ?_⟩
  · have hb := hpref n le_rfl (Nat.zero_le n)
    have hrng : σ '' {u : Fin n | u.val < n} = Set.univ := by
      ext a; simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨σ.symm a, (σ.symm a).is_lt, σ.apply_symm_apply a⟩
    rw [hrng, inter_univ, ← hE] at hb; exact isBasis_ground_iff.mp hb
  · have hlt_eq : σ '' {u : Fin n | u ≤ m} = σ '' {u : Fin n | u.val < m.val + 1} := by
      ext a; simp only [mem_image, mem_ofPred_eq, Fin.le_def]
      exact ⟨fun ⟨u, hu, ha⟩ ↦ ⟨u, by omega, ha⟩, fun ⟨u, hu, ha⟩ ↦ ⟨u, by omega, ha⟩⟩
    rw [hlt_eq, (hpref (m.val + 1) m.is_lt (Nat.zero_le _)).rk_eq_ncard]

private lemma inter_insert_pair_union {B K : Set α} {i j : α} :
    B ∩ insert i (insert j K) = (B ∩ {i, j}) ∪ (B ∩ K) := by
  ext a
  exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨h1, Or.inl h⟩)
      fun h ↦ h.elim (fun h ↦ Or.inl ⟨h1, Or.inr h⟩) (fun hk ↦ Or.inr ⟨h1, hk⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.elim Or.inl (Or.inr ∘ Or.inl)⟩)
      fun ⟨h1, hk⟩ ↦ ⟨h1, Or.inr (Or.inr hk)⟩⟩

private lemma wall_in_normalFanWall_of_basis_ext [Fintype α] {M : Matroid α} (hE : M.E = Set.univ)
    {i j : α} {K : Set α} (hij : i ≠ j) (hiK : i ∉ K) (hjK : j ∉ K)
    (hall : ∀ B, M.IsBasis B K →
      M.IsBasis (insert i B) (insert i (insert j K)) ∧
        M.IsBasis (insert j B) (insert i (insert j K)))
    {W : Set (EuclideanSpace ℝ α)} (hW : IsPermutohedralWall i j K W) :
    ∃ W', IsNormalFanWall (euclideanBasePolytope M) W' ∧ W ⊆ W' := by
  classical
  let R := insert i (insert j K)
  rcases hW with ⟨rK, rL, rfl⟩
  obtain ⟨n, s, hs2, σ, hσK, hσi, hσj, hwall⟩ := wall_chain_equiv hij hiK hjK rK rL
  have hs_lt : s < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hs2
  have hs1_lt : s + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs2
  obtain ⟨B_K, _, _, _, _, hBK_pref⟩ := greedyChainSet_props hE σ σ.injective (s₀ := 0) (I₀ := ∅)
    (by have hemp : σ '' {u : Fin n | u.val < 0} = ∅ := by ext a; simp
        rw [hemp]; exact M.empty_indep.isBasis_self)
  let BK := B_K ∩ K
  have hBK_isBasis : M.IsBasis BK K := by
    simpa [BK, hσK] using hBK_pref s (le_of_lt hs_lt) (Nat.zero_le s)
  obtain ⟨hBiR, hBjR⟩ := hall BK hBK_isBasis
  have hpref_s2 : σ '' {u : Fin n | u.val < s + 2} = R := prefix_lt_s2_eq hs2 σ hσK hσi hσj
  obtain ⟨B₁, _, _, hB₁_R, hBi_sub, hB₁_pref⟩ := greedyChainSet_props hE σ σ.injective
    (s₀ := s + 2) (I₀ := insert i BK) (hpref_s2.symm ▸ hBiR)
  let A := B₁ \ R
  have hB₁_eq : B₁ = insert i BK ∪ A := Subset.antisymm
    (fun a ha ↦ (em (a ∈ R)).elim (fun haR ↦ Or.inl (hB₁_R a ha (hpref_s2.symm ▸ haR)))
      (fun haR ↦ Or.inr ⟨ha, haR⟩))
    (union_subset hBi_sub sdiff_subset)
  have hrng_univ : σ '' {u : Fin n | u.val < n} = Set.univ := by
    ext a; simp only [mem_image, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨σ.symm a, (σ.symm a).is_lt, σ.apply_symm_apply a⟩
  have hB₁_base : M.IsBase B₁ := by
    have hb := hB₁_pref n le_rfl hs2
    rw [hrng_univ, inter_univ, ← hE] at hb; exact isBasis_ground_iff.mp hb
  let B₂ := insert j BK ∪ A
  have hcl_eq : M.closure (insert i BK) = M.closure (insert j BK) :=
    hBiR.closure_eq_closure.trans hBjR.closure_eq_closure.symm
  have hiBK : i ∉ BK := fun h ↦ hiK h.2
  have hjBK : j ∉ BK := fun h ↦ hjK h.2
  have hB₂_pref_R : ∀ k ≤ n, s + 2 ≤ k →
      M.IsBasis (B₂ ∩ (σ '' {u : Fin n | u.val < k})) (σ '' {u : Fin n | u.val < k}) := by
    intro k hkn hsk; have h1 := hB₁_pref k hkn hsk
    have hsub_R : R ⊆ σ '' {u : Fin n | u.val < k} := by
      rw [← hpref_s2]; exact image_mono fun u hu ↦ by dsimp at hu ⊢; exact lt_of_lt_of_le hu hsk
    have hB₁k : B₁ ∩ (σ '' {u : Fin n | u.val < k}) =
        insert i BK ∪ (A ∩ (σ '' {u : Fin n | u.val < k})) := by
      rw [hB₁_eq, union_inter_distrib_right,
        inter_eq_self_of_subset_left (hBiR.subset.trans hsub_R)]
    have hB₂k : B₂ ∩ (σ '' {u : Fin n | u.val < k}) =
        insert j BK ∪ (A ∩ (σ '' {u : Fin n | u.val < k})) := by
      dsimp only [B₂]; rw [union_inter_distrib_right,
        inter_eq_self_of_subset_left (hBjR.subset.trans hsub_R)]
    have hcl_k : σ '' {u : Fin n | u.val < k} ⊆
        M.closure (B₂ ∩ (σ '' {u : Fin n | u.val < k})) := by
      refine h1.subset_closure.trans ?_
      rw [hB₁k, hB₂k, closure_subset_closure_iff_subset_closure (hE ▸ subset_univ _)]
      refine union_subset ?_ ((M.subset_closure _ (hE ▸ subset_univ _)).trans
        (M.closure_subset_closure subset_union_right))
      refine (M.subset_closure _ (hE ▸ subset_univ _)).trans ?_
      rw [hcl_eq]; exact M.closure_subset_closure subset_union_left
    have hdisj1 : Disjoint (insert i BK) (A ∩ (σ '' {u : Fin n | u.val < k})) :=
      disjoint_left.mpr fun a ha1 ha2 ↦ ha2.1.2 (hBiR.subset ha1)
    have hdisj2 : Disjoint (insert j BK) (A ∩ (σ '' {u : Fin n | u.val < k})) :=
      disjoint_left.mpr fun a ha1 ha2 ↦ ha2.1.2 (hBjR.subset ha1)
    have hcard_eq : (B₂ ∩ (σ '' {u : Fin n | u.val < k})).ncard =
        (B₁ ∩ (σ '' {u : Fin n | u.val < k})).ncard := by
      rw [hB₁k, hB₂k, ncard_union_eq hdisj1 (Set.toFinite _) (Set.toFinite _),
        ncard_union_eq hdisj2 (Set.toFinite _) (Set.toFinite _),
        ncard_insert_of_notMem hiBK (Set.toFinite _),
        ncard_insert_of_notMem hjBK (Set.toFinite _)]
    have hrk_ge : (B₂ ∩ (σ '' {u : Fin n | u.val < k})).ncard ≤
        M.rk (B₂ ∩ (σ '' {u : Fin n | u.val < k})) := by
      rw [hcard_eq, ← h1.rk_eq_ncard, ← M.rk_closure_eq (B₂ ∩ _)]; exact M.rk_mono hcl_k
    have hrk_le : M.rk (B₂ ∩ (σ '' {u : Fin n | u.val < k})) ≤
        (B₂ ∩ (σ '' {u : Fin n | u.val < k})).ncard := rk_le_ncard (Set.toFinite _)
    have hind2 : M.Indep (B₂ ∩ (σ '' {u : Fin n | u.val < k})) := by
      obtain ⟨J, hJ⟩ := M.exists_isBasis (B₂ ∩ (σ '' {u : Fin n | u.val < k}))
        (hE ▸ subset_univ _)
      exact (eq_of_subset_of_ncard_le hJ.subset
        (by rw [← hJ.rk_eq_ncard]; omega) (Set.toFinite _)) ▸ hJ.indep
    exact isBasis_iff_indep_closure.mpr ⟨hind2, hcl_k, inter_subset_right⟩
  have hB₂_base : M.IsBase B₂ := by
    have hb := hB₂_pref_R n le_rfl hs2
    rw [hrng_univ, inter_univ, ← hE] at hb; exact isBasis_ground_iff.mp hb
  have hB₁_fx : ∀ m : Fin n, (B₁ ∩ (σ '' {u : Fin n | u ≤ m})).ncard =
      M.rk (σ '' {u : Fin n | u ≤ m}) := fun m ↦ by
    have hlt_eq : σ '' {u : Fin n | u ≤ m} = σ '' {u : Fin n | u.val < m.val + 1} := by
      ext a; simp only [mem_image, mem_ofPred_eq, Fin.le_def]
      exact ⟨fun ⟨u, hu, ha⟩ ↦ ⟨u, by omega, ha⟩, fun ⟨u, hu, ha⟩ ↦ ⟨u, by omega, ha⟩⟩
    rw [hlt_eq]
    by_cases hm : m.val < s
    · have hsubK : σ '' {u : Fin n | u.val < m.val + 1} ⊆ K := by
        rw [← hσK]; exact image_mono fun u hu ↦ by dsimp at hu ⊢; exact lt_of_lt_of_le hu hm
      have hB₁_inter : B₁ ∩ (σ '' {u : Fin n | u.val < m.val + 1}) =
          B_K ∩ (σ '' {u : Fin n | u.val < m.val + 1}) := by
        ext a; simp only [mem_inter_iff]
        refine ⟨fun ⟨ha1, ha2⟩ ↦ ⟨?_, ha2⟩, fun ⟨ha1, ha2⟩ ↦
          ⟨hB₁_eq ▸ Or.inl (Or.inr ⟨ha1, hsubK ha2⟩), ha2⟩⟩
        rcases hB₁_eq ▸ ha1 with (rfl | haBK) | haA
        · exact (hiK (hsubK ha2)).elim
        · exact haBK.1
        · exact (haA.2 (Or.inr (Or.inr (hsubK ha2)))).elim
      rw [hB₁_inter, (hBK_pref (m.val + 1) (by omega) (Nat.zero_le _)).rk_eq_ncard]
    · by_cases hm1 : m.val = s
      · have hset_iK : σ '' {u : Fin n | u.val < m.val + 1} = insert i K := by
          ext a; simp only [mem_image, mem_ofPred_eq, mem_insert_iff]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hu' : u.val < m.val + 1 := hu
            rcases eq_or_ne u.val s with h0 | h0
            · exact Or.inl ((congrArg σ (Fin.ext h0)).trans hσi)
            · exact Or.inr (hσK ▸ ⟨u, Nat.lt_of_le_of_ne (by omega) h0, rfl⟩)
          · rintro (rfl | haK)
            · exact ⟨⟨s, hs_lt⟩, by change s < m.val + 1; omega, hσi⟩
            · rw [← hσK] at haK; obtain ⟨u, hu, rfl⟩ := haK
              have hu' : u.val < s := hu; exact ⟨u, Nat.lt_trans hu' (by omega), rfl⟩
        have hB₁_iK : B₁ ∩ insert i K = insert i BK := by
          ext a; simp only [mem_inter_iff, mem_insert_iff]
          refine ⟨fun ⟨ha1, ha2⟩ ↦ ?_, fun ha ↦ ?_⟩
          · rcases hB₁_eq ▸ ha1 with (rfl | haBK) | haA
            · exact Or.inl rfl
            · exact Or.inr haBK
            · exact (haA.2 (ha2.elim Or.inl (Or.inr ∘ Or.inr))).elim
          · rcases ha with rfl | haBK
            · exact ⟨hB₁_eq ▸ Or.inl (Or.inl rfl), Or.inl rfl⟩
            · exact ⟨hB₁_eq ▸ Or.inl (Or.inr haBK), Or.inr haBK.2⟩
        have hBiK : M.IsBasis (insert i BK) (insert i K) :=
          isBasis_iff_indep_closure.mpr ⟨hBiR.indep, fun a ha ↦
            ha.elim (fun h ↦ M.subset_closure _ hBiR.indep.subset_ground (h ▸ Or.inl rfl))
              (fun haK ↦ M.closure_subset_closure (subset_insert i BK)
                (hBK_isBasis.subset_closure haK)), insert_subset_insert hBK_isBasis.subset⟩
        rw [hset_iK, hB₁_iK, hBiK.rk_eq_ncard]
      · exact (hB₁_pref (m.val + 1) m.is_lt (by omega)).rk_eq_ncard.symm
  have hB₁_nmem_j : j ∉ B₁ := by
    rw [hB₁_eq]; rintro ((hji | hBK) | hA)
    exacts [hij hji.symm, hjBK hBK, hA.2 (Or.inr (Or.inl rfl))]
  have hB₂_nmem_i : i ∉ B₂ := by
    rintro ((hij' | hBK) | hA); exacts [hij hij', hiBK hBK, hA.2 (Or.inl rfl)]
  have hinner_diff : ∀ x : EuclideanSpace ℝ α,
      ⟪euclideanBaseIndicator B₂, x⟫ - ⟪euclideanBaseIndicator B₁, x⟫ = x j - x i := fun x ↦ by
    rw [inner_euclideanBaseIndicator, inner_euclideanBaseIndicator, ← Finset.sum_sub_distrib]
    have hterm : ∀ a : α,
        Set.indicator B₂ (1 : α → ℝ) a * x a - Set.indicator B₁ (1 : α → ℝ) a * x a =
          if a = j then x j else if a = i then -x i else 0 := fun a ↦ by
      by_cases haj : a = j
      · subst haj; simp [hB₁_nmem_j, show a ∈ B₂ from Or.inl (Or.inl rfl)]
      · by_cases hai : a = i
        · subst hai; simp [haj, hB₂_nmem_i, show a ∈ B₁ from hB₁_eq ▸ Or.inl (Or.inl rfl)]
        · have heq_mem : a ∈ B₂ ↔ a ∈ B₁ := by rw [hB₁_eq]; simp [B₂, hai, haj]
          by_cases ha : a ∈ B₁ <;> simp [hai, haj, ha, heq_mem.mpr, mt heq_mem.mp]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hi_er : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ hi_er, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hrest : ∑ a ∈ (Finset.univ.erase j).erase i,
        (if a = j then x j else if a = i then -x i else 0) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have h1 := Finset.mem_erase.mp ha; have h2 := Finset.mem_erase.mp h1.2
        simp [h1.1, h2.1]
    rw [hrest, add_zero]; ring
  let x₀ := wallInteriorVec s σ
  let F := supportFaceSet (euclideanBasePolytope M) x₀
  have hF_face : IsFace (euclideanBasePolytope M) F := isFace_supportFaceSet _ x₀
  have hB₁_max : ∀ y ∈ euclideanBasePolytope M, ⟪y, x₀⟫ ≤ ⟪euclideanBaseIndicator B₁, x₀⟫ :=
    fun y hy ↦ (greedy_prefix_le_and_eq hE σ hB₁_base hB₁_fx (wallInteriorVec_anti s σ) hy).1
  have hB₁_memF : euclideanBaseIndicator B₁ ∈ F :=
    mem_supportFaceSet_iff.mpr ⟨euclideanBaseIndicator_mem hB₁_base, hB₁_max⟩
  have hx₀_ij : x₀ i = x₀ j := by
    rw [← hσi, ← hσj, wallInteriorVec_apply, wallInteriorVec_apply]; dsimp only
    have h2 : ¬ s + 1 < s := by omega
    simp [h2]
  have hB₂_memF : euclideanBaseIndicator B₂ ∈ F :=
    mem_supportFaceSet_iff.mpr ⟨euclideanBaseIndicator_mem hB₂_base, fun y hy ↦ by
      linarith [hB₁_max y hy, hinner_diff x₀]⟩
  have hF_sub_seg : F ⊆ segment ℝ (euclideanBaseIndicator B₁) (euclideanBaseIndicator B₂) := by
    rw [hF_face.eq_convexHull_extremePoints (isPolytope_euclideanBasePolytope M), ← convexHull_pair]
    refine convexHull_mono fun y ⟨hy_ext, hyF⟩ ↦ ?_
    obtain ⟨B, hB, rfl⟩ := basePolytope_extremePoints_subset_indicators M hy_ext
    have heq_in : ⟪euclideanBaseIndicator B, x₀⟫ = ⟪euclideanBaseIndicator B₁, x₀⟫ :=
      le_antisymm (hB₁_max _ (euclideanBaseIndicator_mem hB))
        ((mem_supportFaceSet_iff.mp hyF).2 _ (euclideanBaseIndicator_mem hB₁_base))
    have h_agree_prefix := max_prefix_card_of_mem_supp hE σ hB₁_base hB hB₁_fx heq_in.ge
    have h_out : ∀ u : Fin n, u.val ≠ s → u.val ≠ s + 1 → (σ u ∈ B ↔ σ u ∈ B₁) :=
      fun _ hus hus1 ↦ mem_iff_of_prefix_rk σ h_agree_prefix (fun m _ ↦ hB₁_fx m) hus hus1
    have hcard_R : (B ∩ R).ncard = (B₁ ∩ R).ncard := by
      let mR : Fin n := ⟨s + 1, hs1_lt⟩
      have hmR_eq : σ '' {u : Fin n | u ≤ mR} = R := by
        simpa [Fin.le_def, Nat.lt_succ_iff, mR] using hpref_s2
      rw [← hmR_eq, h_agree_prefix mR (by dsimp [mR]; omega), hB₁_fx mR]
    have hBK_B : B ∩ K = BK := by
      ext a; simp only [BK, mem_inter_iff]
      refine ⟨fun ⟨haB, haK⟩ ↦ ?_, fun ⟨haB_K, haK⟩ ↦ ⟨?_, haK⟩⟩
      · rw [← hσK] at haK; obtain ⟨u, hu, rfl⟩ := haK
        have hu' : u.val < s := hu
        rcases hB₁_eq ▸ (h_out u (by omega) (by omega)).mp haB with (rfl | haBK) | haA
        · exact (hiK (hσK ▸ ⟨u, hu', rfl⟩)).elim
        · exact haBK
        · exact (haA.2 (Or.inr (Or.inr (hσK ▸ ⟨u, hu', rfl⟩)))).elim
      · rw [← hσK] at haK; obtain ⟨u, hu, rfl⟩ := haK
        have hu' : u.val < s := hu
        exact (h_out u (by omega) (by omega)).mpr
          (hB₁_eq ▸ Or.inl (Or.inr ⟨haB_K, hσK ▸ ⟨u, hu', rfl⟩⟩))
    have hi_or_j : (i ∈ B ∧ j ∉ B) ∨ (j ∈ B ∧ i ∉ B) := by
      have hBR1 : B₁ ∩ R = insert i BK := by
        ext a; simp only [R, mem_inter_iff, mem_insert_iff]
        refine ⟨fun ⟨ha1, ha2⟩ ↦ ?_, fun ha ↦ ?_⟩
        · rcases hB₁_eq ▸ ha1 with (rfl | haBK) | haA
          exacts [Or.inl rfl, Or.inr haBK, (haA.2 ha2).elim]
        · rcases ha with rfl | haBK
          exacts [⟨hB₁_eq ▸ Or.inl (Or.inl rfl), Or.inl rfl⟩,
            ⟨hB₁_eq ▸ Or.inl (Or.inr haBK), Or.inr (Or.inr haBK.2)⟩]
      have hcard1 : (B₁ ∩ R).ncard = BK.ncard + 1 := by
        rw [hBR1, ncard_insert_of_notMem hiBK (Set.toFinite _)]
      have hB_decomp : B ∩ R = (B ∩ {i, j}) ∪ BK := by
        simpa [R, hBK_B] using (inter_insert_pair_union (B := B) (K := K) (i := i) (j := j))
      have hdisj : Disjoint (B ∩ {i, j}) BK :=
        disjoint_left.mpr fun a ⟨_, ha⟩ haBK ↦
          ha.elim (fun h ↦ hiK (h ▸ haBK.2)) (fun h ↦ hjK (h ▸ haBK.2))
      have hcard_ij : (B ∩ {i, j}).ncard = 1 := by
        rw [hB_decomp, ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hcard_R; omega
      obtain ⟨x, hx⟩ := ncard_eq_one.mp hcard_ij
      have hx' : x ∈ B ∩ {i, j} := hx ▸ rfl
      rcases hx'.2 with rfl | rfl
      · exact Or.inl ⟨hx'.1, fun hjB ↦
          hij ((by rw [← hx]; exact ⟨hjB, Or.inr rfl⟩ : j ∈ ({x} : Set α)).symm)⟩
      · exact Or.inr ⟨hx'.1, fun hiB ↦
          hij (by rw [← hx]; exact ⟨hiB, Or.inl rfl⟩ : i ∈ ({x} : Set α))⟩
    have hB_eq : B = B₁ ∨ B = B₂ := by
      rcases hi_or_j with ⟨hiB, hjB⟩ | ⟨hjB, hiB⟩
      · left; ext a
        by_cases hai : a = i
        · subst hai; simp [hiB, hB₁_eq]
        · by_cases haj : a = j
          · subst haj; exact iff_of_false hjB hB₁_nmem_j
          · obtain ⟨u, rfl⟩ := σ.surjective a
            exact h_out u (fun h ↦ hai ((congrArg σ (Fin.ext h)).trans hσi))
              (fun h ↦ haj ((congrArg σ (Fin.ext h)).trans hσj))
      · right; ext a
        by_cases hai : a = i
        · subst hai; simp [hiB, hB₂_nmem_i]
        · by_cases haj : a = j
          · subst haj; simp [hjB, B₂]
          · obtain ⟨u, rfl⟩ := σ.surjective a
            have h1 := h_out u (fun h ↦ hai ((congrArg σ (Fin.ext h)).trans hσi))
              (fun h ↦ haj ((congrArg σ (Fin.ext h)).trans hσj))
            have h2 : σ u ∈ B₂ ↔ σ u ∈ B₁ := by rw [hB₁_eq]; simp [B₂, hai, haj]
            exact h1.trans h2.symm
    rcases hB_eq with rfl | rfl; exacts [mem_insert _ _, mem_insert_of_mem _ rfl]
  refine ⟨normalCone (euclideanBasePolytope M) F, ⟨F, hF_face, ?_, rfl⟩, ?_⟩
  · have hne_ind : euclideanBaseIndicator B₁ ≠ euclideanBaseIndicator B₂ := fun heq ↦ by
      have hi1 : (WithLp.equiv 2 (α → ℝ) (euclideanBaseIndicator B₁)) i = 1 := by
        simp [euclideanBaseIndicator_def, hB₁_eq]
      have hi2 : (WithLp.equiv 2 (α → ℝ) (euclideanBaseIndicator B₂)) i = 0 := by
        simp [euclideanBaseIndicator_def, hB₂_nmem_i]
      rw [heq] at hi1; linarith
    have hlo : 1 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
      have hspan := vectorSpan_mono ℝ (pair_subset hB₁_memF hB₂_memF)
      rw [vectorSpan_pair] at hspan
      have := Submodule.finrank_mono hspan
      rwa [finrank_span_singleton (vsub_ne_zero.mpr hne_ind)] at this
    have hhi : Module.finrank ℝ (vectorSpan ℝ F) ≤ 1 := by
      have hspan := vectorSpan_mono ℝ hF_sub_seg
      have hsp2 : vectorSpan ℝ (segment ℝ (euclideanBaseIndicator B₁) (euclideanBaseIndicator B₂)) ≤
          ℝ ∙ (euclideanBaseIndicator B₁ -ᵥ euclideanBaseIndicator B₂) := by
        rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
          direction_affineSpan, vectorSpan_pair]
      have hfin := Submodule.finrank_mono (hspan.trans hsp2)
      rwa [finrank_span_singleton (vsub_ne_zero.mpr hne_ind)] at hfin
    omega
  · intro x hxW; have hx_wall := (hwall x).mp hxW
    refine mem_normalCone_iff.mpr fun z hzF ↦ mem_supportFaceSet_iff.mpr
      ⟨supportFaceSet_subset _ _ hzF, fun y hyP ↦ ?_⟩
    have hB₁_max' : ∀ w ∈ euclideanBasePolytope M, ⟪w, x⟫ ≤ ⟪euclideanBaseIndicator B₁, x⟫ :=
      fun w hw ↦ (greedy_prefix_le_and_eq hE σ hB₁_base hB₁_fx hx_wall.2 hw).1
    have hB₂_eq_in : ⟪euclideanBaseIndicator B₂, x⟫ = ⟪euclideanBaseIndicator B₁, x⟫ := by
      have hdiff := hinner_diff x
      have hxij : x j - x i = 0 := by rw [← hσi, ← hσj, hx_wall.1, sub_self]
      linarith
    have hz_seg : z ∈ (fun θ : ℝ ↦ (1 - θ) • euclideanBaseIndicator B₁ +
        θ • euclideanBaseIndicator B₂) '' Icc 0 1 := by
      rw [← segment_eq_image ℝ]; exact hF_sub_seg hzF
    obtain ⟨θ, _, hθ⟩ := hz_seg
    have hz_eq : ⟪z, x⟫ = ⟪euclideanBaseIndicator B₁, x⟫ := by
      rw [← hθ, inner_add_left, inner_smul_left, inner_smul_left, hB₂_eq_in]
      simp only [conj_trivial]; ring
    linarith [hB₁_max' y hyP]

/-- Full seven-way equivalence (**Proposition `\label{dependenceequiv}`**, paper lines 183–195)
for a matroid `M` on a finite ground set `M.E = Set.univ`, `K ⊆ Set.univ`, and distinct
`i, j ∉ K`. -/
theorem matroidCI_dep_tfae [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    {i j : α} {K : Set α} (hKE : K ⊆ Set.univ) (hij : i ≠ j) (hiK : i ∉ K) (hjK : j ∉ K) :
    List.TFAE
      [ (matroidCI M).Dep i j K,
        M.rk (insert i K) = M.rk K + 1 ∧ M.rk (insert j K) = M.rk K + 1 ∧
          M.rk (insert i (insert j K)) = M.rk K + 1,
        (∃ C, M.IsCircuit C ∧ {i, j} ⊆ C ∧ C ⊆ insert i (insert j K)) ∧
          ∀ C, M.IsCircuit C → C ⊆ insert i (insert j K) → ({i, j} ⊆ C ∨ Disjoint C {i, j}),
        (M ↾ insert i (insert j K)).IsCocircuit {i, j},
        ∀ B, M.IsBasis B K → M.IsBasis (insert i B) (insert i (insert j K)) ∧
          M.IsBasis (insert j B) (insert i (insert j K)),
        ∃ B, M.IsBasis B K ∧ M.IsBasis (insert i B) (insert i (insert j K)) ∧
          M.IsBasis (insert j B) (insert i (insert j K)),
        ∀ W, IsPermutohedralWall i j K W →
          ∃ W', IsNormalFanWall (euclideanBasePolytope M) W' ∧ W ⊆ W' ] := by
  classical
  have hiE : i ∈ M.E := hE ▸ trivial
  have hjE : j ∈ M.E := hE ▸ trivial
  have hKE' : K ⊆ M.E := hE ▸ hKE
  have hsix := matroidCI_dep_tfae_six M hKE' hij hiE hjE hiK hjK
  have h5_iff_1 := hsix.out 5 1
  let R := insert i (insert j K)
  have h7_iff_1 : (∀ W, IsPermutohedralWall i j K W →
        ∃ W', IsNormalFanWall (euclideanBasePolytope M) W' ∧ W ⊆ W') ↔
      (matroidCI M).Dep i j K := by
    rw [← h5_iff_1]
    refine ⟨fun hwall7 ↦ ?_, fun hall W hW ↦
      wall_in_normalFanWall_of_basis_ext hE hij hiK hjK hall hW⟩
    let _ : Fintype K := Fintype.ofFinite K
    let L : Set α := Set.univ \ R
    let _ : Fintype L := Fintype.ofFinite L
    let rK : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
    let rL : LinearOrder L := LinearOrder.lift' (Fintype.equivFin L) (Fintype.equivFin L).injective
    obtain ⟨W', ⟨F, hF_face, hF_dim, rfl⟩, hW_sub⟩ :=
      hwall7 (permutohedralWall i j K rK rL) ⟨rK, rL, rfl⟩
    obtain ⟨n, s, hs2, σ, hσK, hσi, hσj, hwall⟩ := wall_chain_equiv hij hiK hjK rK rL
    have hs_lt : s < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hs2
    have hs1_lt : s + 1 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs2
    let x₀ := wallInteriorVec s σ
    have hx₀_wall : x₀ ∈ permutohedralWall i j K rK rL := by
      rw [hwall]
      refine ⟨?_, fun u v huv ↦ wallInteriorVec_anti s σ u v huv⟩
      rw [wallInteriorVec_apply, wallInteriorVec_apply]; dsimp only
      have h2 : ¬ s + 1 < s := by omega
      simp [h2]
    have hF_sub_supp : F ⊆ supportFaceSet (euclideanBasePolytope M) x₀ :=
      mem_normalCone_iff.mp (hW_sub hx₀_wall)
    have hF_hull := hF_face.eq_convexHull_extremePoints (isPolytope_euclideanBasePolytope M)
    let E_F := (euclideanBasePolytope M).extremePoints ℝ ∩ F
    have hEF_not_sub : ¬ E_F.Subsingleton := fun hsub ↦ by
      rcases E_F.eq_empty_or_nonempty with hemp | ⟨v, hv⟩
      · have he : F = ∅ := by simpa [E_F, hemp] using hF_hull
        rw [he, vectorSpan_empty, finrank_bot] at hF_dim; omega
      · have hsing : E_F = {v} :=
          Subset.antisymm (fun z hz ↦ hsub hz hv) (singleton_subset_iff.mpr hv)
        have he : F = {v} := by simpa [E_F, hsing] using hF_hull
        rw [he, vectorSpan_singleton, finrank_bot] at hF_dim; omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := not_subsingleton_iff.mp hEF_not_sub
    obtain ⟨B₁, hB₁, rfl⟩ := basePolytope_extremePoints_subset_indicators M hy₁.1
    obtain ⟨B₂, hB₂, rfl⟩ := basePolytope_extremePoints_subset_indicators M hy₂.1
    obtain ⟨B₀, hB₀_base, hB₀_fx⟩ := greedy_base_prefix hE σ
    have hmax_eq : ∀ {B : Set α}, M.IsBase B → euclideanBaseIndicator B ∈ F →
        (∀ m : Fin n, m.val ≠ s → (B ∩ (σ '' {u : Fin n | u ≤ m})).ncard =
          M.rk (σ '' {u : Fin n | u ≤ m})) := fun {B} hB hBF ↦
      max_prefix_card_of_mem_supp hE σ hB₀_base hB hB₀_fx
        ((mem_supportFaceSet_iff.mp (hF_sub_supp hBF)).2 _ (euclideanBaseIndicator_mem hB₀_base))
    have h_agree_outside : ∀ u : Fin n, u.val ≠ s → u.val ≠ s + 1 → (σ u ∈ B₁ ↔ σ u ∈ B₂) :=
      fun _ hus hus1 ↦ mem_iff_of_prefix_rk σ (hmax_eq hB₁ hy₁.2) (hmax_eq hB₂ hy₂.2) hus hus1
    have hB_ne : B₁ ≠ B₂ := fun h ↦ hy_ne (congrArg euclideanBaseIndicator h)
    have hBK1 : M.rk K = (B₁ ∩ K).ncard := by
      by_cases hs0 : s = 0
      · have hK0 : K = ∅ := by rw [← hσK, hs0]; ext a; simp
        simp [hK0]
      · let mK : Fin n :=
          ⟨s - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hs0) Nat.one_pos) hs_lt.le⟩
        have hmK_eq : σ '' {u : Fin n | u ≤ mK} = K := by
          rw [← hσK]; ext a; simp only [mem_image, mem_ofPred_eq, Fin.le_def, mK]
          exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, by omega, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, by omega, h⟩⟩
        exact (hmK_eq ▸ hmax_eq hB₁ hy₁.2 mK (by dsimp [mK]; omega)).symm
    have hprefR : σ '' {u : Fin n | u ≤ (⟨s + 1, hs1_lt⟩ : Fin n)} = R := by
      simpa [Fin.le_def, Nat.lt_succ_iff] using prefix_lt_s2_eq hs2 σ hσK hσi hσj
    have hBR1 : M.rk R = (B₁ ∩ R).ncard :=
      (hprefR ▸ hmax_eq hB₁ hy₁.2 ⟨s + 1, hs1_lt⟩ (Nat.succ_ne_self s)).symm
    have hBR2 : M.rk R = (B₂ ∩ R).ncard :=
      (hprefR ▸ hmax_eq hB₂ hy₂.2 ⟨s + 1, hs1_lt⟩ (Nat.succ_ne_self s)).symm
    have hBK_eq : B₁ ∩ K = B₂ ∩ K := by
      ext a; simp only [mem_inter_iff]
      refine and_congr_left fun haK ↦ ?_
      rw [← hσK] at haK; obtain ⟨u, hu, rfl⟩ := haK
      have hu' : u.val < s := hu; exact h_agree_outside u (Nat.ne_of_lt hu') (by omega)
    have h_diff_ij : ¬ ((i ∈ B₁ ↔ i ∈ B₂) ∧ (j ∈ B₁ ↔ j ∈ B₂)) := by
      rintro ⟨hi_iff, hj_iff⟩; apply hB_ne; ext a; obtain ⟨u, rfl⟩ := σ.surjective a
      rcases eq_or_ne u.val s with hus | hus
      · rw [(congrArg σ (Fin.ext hus)).trans hσi]; exact hi_iff
      · rcases eq_or_ne u.val (s + 1) with hus1 | hus1
        · rw [(congrArg σ (Fin.ext hus1)).trans hσj]; exact hj_iff
        · exact h_agree_outside u hus hus1
    let BK := B₁ ∩ K
    have hBK_basis : M.IsBasis BK K :=
      isBasis_of_ncard_eq_rk (hB₁.indep.subset inter_subset_left) inter_subset_right hKE' hBK1
        fun _ hJ ↦ hJ.indep.finite
    have hB1R_decomp : B₁ ∩ R = (B₁ ∩ {i, j}) ∪ BK := inter_insert_pair_union
    have hB2R_decomp : B₂ ∩ R = (B₂ ∩ {i, j}) ∪ BK := by
      change B₂ ∩ R = (B₂ ∩ {i, j}) ∪ (B₁ ∩ K); rw [hBK_eq]; exact inter_insert_pair_union
    have hdisj_BK : ∀ S ⊆ ({i, j} : Set α), Disjoint S BK :=
      fun S hS ↦ disjoint_left.mpr fun a haS haBK ↦
        (hS haS).elim (fun h ↦ hiK (h ▸ haBK.2)) (fun h ↦ hjK (h ▸ haBK.2))
    have hc_ij : (B₁ ∩ {i, j}).ncard = (B₂ ∩ {i, j}).ncard := by
      have h1 : (B₁ ∩ R).ncard = (B₁ ∩ {i, j}).ncard + BK.ncard := by
        rw [hB1R_decomp, ncard_union_eq (hdisj_BK _ inter_subset_right)
          (Set.toFinite _) (Set.toFinite _)]
      have h2 : (B₂ ∩ R).ncard = (B₂ ∩ {i, j}).ncard + BK.ncard := by
        rw [hB2R_decomp, ncard_union_eq (hdisj_BK _ inter_subset_right)
          (Set.toFinite _) (Set.toFinite _)]
      omega
    have h_diff_ne : B₁ ∩ {i, j} ≠ B₂ ∩ {i, j} := fun heq ↦ h_diff_ij
      ⟨⟨fun h ↦ ((Set.ext_iff.mp heq i).mp ⟨h, Or.inl rfl⟩).1,
        fun h ↦ ((Set.ext_iff.mp heq i).mpr ⟨h, Or.inl rfl⟩).1⟩,
       ⟨fun h ↦ ((Set.ext_iff.mp heq j).mp ⟨h, Or.inr rfl⟩).1,
        fun h ↦ ((Set.ext_iff.mp heq j).mpr ⟨h, Or.inr rfl⟩).1⟩⟩
    have h_card1 : (B₁ ∩ {i, j}).ncard = 1 := by
      have hle : (B₁ ∩ {i, j}).ncard ≤ 2 :=
        (ncard_le_ncard inter_subset_right (Set.toFinite _)).trans (ncard_pair hij).le
      rcases Nat.le_iff_lt_or_eq.mp hle with hlt | h2
      · rcases Nat.eq_zero_or_pos (B₁ ∩ {i, j}).ncard with h0 | _
        · have e1 : B₁ ∩ {i, j} = ∅ := (ncard_eq_zero (Set.toFinite _)).mp h0
          have e2 : B₂ ∩ {i, j} = ∅ := (ncard_eq_zero (Set.toFinite _)).mp (hc_ij.symm.trans h0)
          exact (h_diff_ne (e1.trans e2.symm)).elim
        · omega
      · have e1 : B₁ ∩ {i, j} = {i, j} :=
          eq_of_subset_of_ncard_le inter_subset_right (by rw [ncard_pair hij, h2]) (Set.toFinite _)
        have e2 : B₂ ∩ {i, j} = {i, j} :=
          eq_of_subset_of_ncard_le inter_subset_right (by rw [ncard_pair hij, ← hc_ij, h2])
            (Set.toFinite _)
        exact (h_diff_ne (e1.trans e2.symm)).elim
    obtain ⟨x₁, hx₁⟩ := ncard_eq_one.mp h_card1
    obtain ⟨x₂, hx₂⟩ := ncard_eq_one.mp (hc_ij.symm.trans h_card1)
    have hx₁_mem : x₁ ∈ B₁ ∩ {i, j} := hx₁ ▸ rfl
    have hx₂_mem : x₂ ∈ B₂ ∩ {i, j} := hx₂ ▸ rfl
    have hx_ne : x₁ ≠ x₂ := fun h ↦ h_diff_ne (hx₁.trans (h ▸ hx₂.symm))
    have hB1R_basis : M.IsBasis (B₁ ∩ R) R :=
      isBasis_of_ncard_eq_rk (hB₁.indep.subset inter_subset_left) inter_subset_right
        (hE ▸ subset_univ R) hBR1 fun _ hJ ↦ hJ.indep.finite
    have hB2R_basis : M.IsBasis (B₂ ∩ R) R :=
      isBasis_of_ncard_eq_rk (hB₂.indep.subset inter_subset_left) inter_subset_right
        (hE ▸ subset_univ R) hBR2 fun _ hJ ↦ hJ.indep.finite
    refine (hsix.out 5 6 (h₁ := rfl) (h₂ := rfl)).mpr ⟨BK, hBK_basis, ?_⟩
    rcases hx₁_mem.2 with rfl | rfl <;> rcases hx₂_mem.2 with rfl | rfl
    · exact (hx_ne rfl).elim
    · rw [hx₁, singleton_union] at hB1R_decomp; rw [hx₂, singleton_union] at hB2R_decomp
      exact ⟨hB1R_decomp ▸ hB1R_basis, hB2R_decomp ▸ hB2R_basis⟩
    · rw [hx₁, singleton_union] at hB1R_decomp; rw [hx₂, singleton_union] at hB2R_decomp
      exact ⟨hB2R_decomp ▸ hB2R_basis, hB1R_decomp ▸ hB1R_basis⟩
    · exact (hx_ne rfl).elim
  refine List.tfae_of_forall (b := (matroidCI M).Dep i j K) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Iff.rfl, hsix.out 2 1, hsix.out 3 1, hsix.out 4 1, hsix.out 5 1, hsix.out 6 1, h7_iff_1]

/-- Non-vacuity witness for **Lemma `\label{cdcircle}`** and
**Proposition `\label{dependenceequiv}`** on `U_{2,4}` (`Matroid.unif 2 4`): `(0, 1 | {2})` is
conditionally dependent in `[[U_{2,4}]]`, and every permutohedral wall of `(01 | {2})` lies in
a wall of `𝒩(𝒫_{U_{2,4}})`. -/
theorem unif_two_four_dep_witness :
    (matroidCI (Matroid.unif 2 4)).Dep 0 1 {2} ∧
      (∀ W, IsPermutohedralWall (0 : Fin 4) 1 {2} W →
        ∃ W', IsNormalFanWall (euclideanBasePolytope (Matroid.unif 2 4)) W' ∧ W ⊆ W') := by
  have htfae := matroidCI_dep_tfae (Matroid.unif 2 4) (unif_ground 2 4)
    (subset_univ ({2} : Set (Fin 4))) (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)
  have hdep : (matroidCI (Matroid.unif 2 4)).Dep 0 1 {2} := by
    rw [matroidCI_dep_iff_rk, mem_ciStatements_mkStmt_iff]
    refine ⟨⟨by decide, trivial, trivial, subset_univ _, by decide, by decide⟩, ?_⟩
    have h2 : ({2} : Set (Fin 4)).ncard = 1 := ncard_singleton _
    have h02 : (insert (0 : Fin 4) ({2} : Set (Fin 4))).ncard = 2 := by
      rw [ncard_insert_of_notMem (by decide) (Set.toFinite _), h2]
    have h12 : (insert (1 : Fin 4) ({2} : Set (Fin 4))).ncard = 2 := by
      rw [ncard_insert_of_notMem (by decide) (Set.toFinite _), h2]
    have h012 : (insert (0 : Fin 4) (insert (1 : Fin 4) ({2} : Set (Fin 4)))).ncard = 3 := by
      rw [ncard_insert_of_notMem (by decide) (Set.toFinite _), h12]
    rw [unif_rk_eq, unif_rk_eq, unif_rk_eq, unif_rk_eq, h2, h02, h12, h012]; decide
  exact ⟨hdep, (htfae.out 1 7).mp hdep⟩

end WallEquivalence

end Papers.arxiv_2303_06668
