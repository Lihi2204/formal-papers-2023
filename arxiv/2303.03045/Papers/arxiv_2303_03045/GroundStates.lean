module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Rahmatullaev, M. A. Rasulova, J. N
   Asqarov, "Ground states and Gibbs measures of Ising model with competing interactions and an
   external field on a Cayley tree", arXiv:2303.03045 (v1), https://arxiv.org/abs/2303.03045v1,
   DOI: https://doi.org/10.1007/s10955-023-03129-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03045.Defs

/-!
# Ground States of the Competing-Interaction Ising Model with Constant External Field

Proofs of the unit-ball energy reduction (Equation (4) and Lemma 1), exact inequalities for the
parameter regions $A_{\pm, m}$ for general $k \ge 1$ and $k = 2$, and the complete ground-state
classifications for constant nonzero external field $\alpha \ne 0$ (Theorems 1, 2, and 3).

## Main declarations

* `Papers.arxiv_2303_03045.dist_eq_two_of_mem_directNeighbors_ne`,
  `Papers.arxiv_2303_03045.existsUnique_center_sym2Dist_two`,
  `Papers.arxiv_2303_03045.mem_unitBall_sym2_dist_two_iff`.
* `Papers.arxiv_2303_03045.competingRelativeHam_eq_finsum_constFieldBallEnergy` (Equation (4) in
  relative form).
* `Papers.arxiv_2303_03045.ballEnergy_eq_energyLevel`,
  `Papers.arxiv_2303_03045.constFieldBallEnergy_eq_energyLevel` (Lemma 1),
  `Papers.arxiv_2303_03045.exists_config_constFieldBallEnergy_eq_energyLevel`.
* `Papers.arxiv_2303_03045.mem_paramRegion_zero_iff`,
  `Papers.arxiv_2303_03045.mem_paramRegion_middle_iff`,
  `Papers.arxiv_2303_03045.mem_paramRegion_succ_iff`,
  `Papers.arxiv_2303_03045.iUnion_paramRegion_eq_univ`,
  `Papers.arxiv_2303_03045.paramRegion_two_true_zero`, …,
  `Papers.arxiv_2303_03045.paramRegion_two_false_three`,
  `Papers.arxiv_2303_03045.paramRegion_true_inter_false_subset_alpha_zero`.
* `Papers.arxiv_2303_03045.IsGroundState.isTransInvariant_of_ne_zero`,
  `Papers.arxiv_2303_03045.isGroundState_iff_of_ne_zero`,
  `Papers.arxiv_2303_03045.theorem1_const_field`,
  `Papers.arxiv_2303_03045.theorem2_weakly_periodic_groundStates`,
  `Papers.arxiv_2303_03045.theorem3_groundState_iff_transInvariant`,
  `Papers.arxiv_2303_03045.exists_groundState_constField_witnesses`.

## Source correspondence

Corresponds to Section 2 of Rahmatullaev, Rasulova, and Asqarov (`arXiv:2303.03045v1`):
* Equation (4) ($H(\sigma) = \sum_{b \in M} U(\sigma_b)$ in relative form):
  `competingRelativeHam_eq_finsum_constFieldBallEnergy`.
* Lemma 1 (energy spectrum $U_{\pm, i}$): `constFieldBallEnergy_eq_energyLevel` and
  `exists_config_constFieldBallEnergy_eq_energyLevel`.
* Equation (6) and $k = 2$ region formulas: `mem_paramRegion_zero_iff`,
  `mem_paramRegion_middle_iff`, `mem_paramRegion_succ_iff`, `iUnion_paramRegion_eq_univ`, and
  `paramRegion_two_*`.
* Theorem 1 (translation-invariant and $H_A$-periodic ground states for $k = 2$, $\alpha \ne 0$):
  `theorem1_const_field`.
* Theorem 2 ($H_A$-weakly periodic ground states for $k = 2$, $\alpha \ne 0$):
  `theorem2_weakly_periodic_groundStates`.
* Theorem 3 (all ground states are translation-invariant when $\alpha \ne 0$):
  `theorem3_groundState_iff_transInvariant` and `isGroundState_iff_of_ne_zero`.

## Formalization Notes

None (minor sign slip $J_1 + 4 J_2 \le 0$ vs. $J_1 + 4 J_2 \ge 0$ inside the proof prose of
Theorem 1.2 does not affect the theorem statements).
-/

@[expose] public section

namespace Papers.arxiv_2303_03045

open ProbabilityTheory

section TreeDistanceTwoAndRelativeHam

variable {k : ℕ}

/-- Distinct nearest neighbors $x \ne y$ of a center $c$ in $\Gamma^k$ satisfy $d(x, y) = 2$. -/
theorem dist_eq_two_of_mem_directNeighbors_ne {c x y : CayleyGroup k}
    (hx : x ∈ directNeighbors k c) (hy : y ∈ directNeighbors k c) (hne : x ≠ y) :
    (cayleyTree k).dist x y = 2 := by
  have hadj_xc : (cayleyTree k).Adj x c := (mem_directNeighbors_iff.mp hx).symm
  have hadj_cy : (cayleyTree k).Adj c y := mem_directNeighbors_iff.mp hy
  let p : (cayleyTree k).Walk x y :=
    SimpleGraph.Walk.cons hadj_xc (SimpleGraph.Walk.cons hadj_cy SimpleGraph.Walk.nil)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
    simp [p, hadj_xc.ne, hne, hadj_cy.ne]
  obtain ⟨q, hq_path, hq_len⟩ := (cayleyTree_connected k).exists_path_of_dist x y
  have heq := congrArg SimpleGraph.Walk.length
    (((cayleyTree_isTree k).existsUnique_path x y).unique hp hq_path)
  simpa [p] using hq_len.symm.trans heq.symm

/-- Every unordered pair `s(x, y)` in $\Gamma^k$ at distance $2$ has a unique midpoint $c$,
equivalently a unique unit ball $b_c$ containing both $x$ and $y$. -/
theorem existsUnique_center_sym2Dist_two {p : Sym2 (CayleyGroup k)} (hp : sym2Dist p = 2) :
    ∃! c : CayleyGroup k, p ∈ (unitBall k c).sym2 := by
  induction p using Sym2.ind with
  | _ x y =>
    have hxy : (cayleyTree k).dist x y = 2 := by simpa [sym2Dist_mk] using hp
    have hne : x ≠ y := by
      intro h
      subst h
      simp at hxy
    have hnadj : ¬ (cayleyTree k).Adj x y := by
      intro hadj
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega
    obtain ⟨q, hq_path, hq_len⟩ := (cayleyTree_connected k).exists_path_of_dist x y
    have hq2 : q.length = 2 := hq_len.trans hxy
    cases q with
    | nil => simp at hq2
    | @cons _ c _ hadj_xc q1 =>
      cases q1 with
      | nil => simp at hq2
      | @cons _ y' _ hadj_cy q2 =>
        cases q2 with
        | nil =>
          refine ⟨c, ?_, ?_⟩
          · dsimp only
            rw [Finset.mk_mem_sym2_iff]
            exact ⟨adj_mem_unitBall hadj_xc.symm, adj_mem_unitBall hadj_cy⟩
          · intro c' hc'
            rw [Finset.mk_mem_sym2_iff, mem_unitBall_iff, mem_unitBall_iff] at hc'
            have hx_ne : x ≠ c' := by
              intro h
              have h1 : (cayleyTree k).dist c' y ≤ 1 := hc'.2
              rw [← h] at h1
              omega
            have hy_ne : c' ≠ y := by
              intro h
              have h1 : (cayleyTree k).dist c' x ≤ 1 := hc'.1
              rw [h, SimpleGraph.dist_comm] at h1
              omega
            have hxc' : (cayleyTree k).Adj x c' := by
              rw [← SimpleGraph.dist_eq_one_iff_adj, SimpleGraph.dist_comm]
              have hpos : 0 < (cayleyTree k).dist c' x :=
                (cayleyTree_connected k).pos_dist_of_ne hx_ne.symm
              have := hc'.1
              omega
            have hc'y : (cayleyTree k).Adj c' y := by
              rw [← SimpleGraph.dist_eq_one_iff_adj]
              have hpos : 0 < (cayleyTree k).dist c' y :=
                (cayleyTree_connected k).pos_dist_of_ne hy_ne
              have := hc'.2
              omega
            let q' : (cayleyTree k).Walk x y :=
              SimpleGraph.Walk.cons hxc' (SimpleGraph.Walk.cons hc'y SimpleGraph.Walk.nil)
            have hq' : q'.IsPath := SimpleGraph.Walk.IsPath.mk' <| by
              simp [q', hx_ne, hne, hy_ne]
            have huniq := ((cayleyTree_isTree k).existsUnique_path x y).unique hq' hq_path
            exact congrArg SimpleGraph.Walk.snd huniq
        | cons _ _ => simp at hq2

/-- In $(b_c)^{\mathrm{sym2}}$, unordered pairs at distance $2$ are precisely non-diagonal pairs
from $S_1(c)$. -/
theorem mem_unitBall_sym2_dist_two_iff {c : CayleyGroup k} {p : Sym2 (CayleyGroup k)} :
    (p ∈ (unitBall k c).sym2 ∧ sym2Dist p = 2) ↔
      (p ∈ (directNeighbors k c).sym2 ∧ ¬ p.IsDiag) := by
  induction p using Sym2.ind with
  | _ x y =>
    simp only [Finset.mk_mem_sym2_iff, sym2Dist_mk, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hdist⟩
      have hne : x ≠ y := by
        rintro rfl
        simp at hdist
      have hxc : x ≠ c := by
        rintro rfl
        have := mem_unitBall_iff.mp hy
        omega
      have hyc : y ≠ c := by
        rintro rfl
        have := mem_unitBall_iff.mp hx
        rw [SimpleGraph.dist_comm] at hdist
        omega
      rw [unitBall_def, Finset.mem_insert] at hx hy
      exact ⟨⟨hx.resolve_left hxc, hy.resolve_left hyc⟩, hne⟩
    · rintro ⟨⟨hx, hy⟩, hne⟩
      refine ⟨⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy⟩,
        dist_eq_two_of_mem_directNeighbors_ne hx hy hne⟩

private lemma sym2_mk_left_inj (a : CayleyGroup k) : Function.Injective (Sym2.mk a) := by
  intro b₁ b₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

/-- Combinatorial identity for spin products over all distinct unordered pairs in a finset. -/
theorem two_mul_sum_sym2_offDiag_spinProd (S : Finset (CayleyGroup k)) (σ : CayleyGroup k → Bool) :
    2 * ∑ p ∈ S.sym2 with ¬ p.IsDiag, sym2SpinProd σ p =
      (∑ x ∈ S, isingSpin (σ x)) ^ 2 - (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : ((insert a s).sym2.filter fun p ↦ ¬ p.IsDiag) =
        Finset.disjUnion (s.map ⟨Sym2.mk a, sym2_mk_left_inj a⟩)
          (s.sym2.filter fun p ↦ ¬ p.IsDiag) (by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            rw [Finset.mem_map] at hp1
            rcases hp1 with ⟨b, _, rfl⟩
            simp only [Function.Embedding.coeFn_mk, Finset.mem_filter,
              Finset.mk_mem_sym2_iff] at hp2
            exact ha hp2.1.1) := by
      ext p
      induction p using Sym2.ind with
      | _ x y =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff,
          Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert]
        constructor
        · rintro ⟨⟨rfl | hx, rfl | hy⟩, hxy⟩
          · exact absurd rfl hxy
          · left; exact ⟨y, hy, rfl⟩
          · left; exact ⟨x, hx, Sym2.eq_swap⟩
          · right; exact ⟨⟨hx, hy⟩, hxy⟩
        · rintro (⟨b, hb, h⟩ | ⟨⟨hx, hy⟩, hxy⟩)
          · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨⟨Or.inl rfl, Or.inr hb⟩, fun heq ↦ ha (heq ▸ hb)⟩
            · refine ⟨⟨Or.inr hb, Or.inl rfl⟩, fun heq ↦ ha (heq.symm ▸ hb)⟩
          · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
    rw [hsplit, Finset.sum_disjUnion, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, sym2SpinProd_mk]
    have hlin : (∑ b ∈ s, isingSpin (σ a) * isingSpin (σ b)) =
        isingSpin (σ a) * ∑ b ∈ s, isingSpin (σ b) := (Finset.mul_sum _ _ _).symm
    have hsq : isingSpin (σ a) ^ 2 = 1 := isingSpin_sq (σ a)
    rw [mul_add, hlin, ih, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    linear_combination -hsq

/-- Helper expanding the nearest-neighbor sum at center $c$ in terms of `flippedNeighborCount`. -/
theorem sum_directNeighbors_isingSpin_mul (k : ℕ) (σ : CayleyGroup k → Bool)
    (c : CayleyGroup k) :
    ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) =
      (k + 1 : ℝ) - 2 * (flippedNeighborCount k σ c : ℝ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (directNeighbors k c) (fun x ↦ σ x ≠ σ c)
    (fun x ↦ isingSpin (σ x) * isingSpin (σ c))
  have hneg_term : ∀ x ∈ (directNeighbors k c).filter (fun x ↦ σ x ≠ σ c),
      isingSpin (σ x) * isingSpin (σ c) = (-1 : ℝ) := by
    intro x hx
    have hne : σ x ≠ σ c := (Finset.mem_filter.mp hx).2
    cases h1 : σ x <;> cases h2 : σ c <;> simp_all [isingSpin_true, isingSpin_false]
  have hneg : ∑ x ∈ (directNeighbors k c).filter (fun x ↦ σ x ≠ σ c),
      isingSpin (σ x) * isingSpin (σ c) = - (flippedNeighborCount k σ c : ℝ) := by
    rw [flippedNeighborCount_def, Finset.sum_congr rfl hneg_term, Finset.sum_const, nsmul_eq_mul]
    ring
  have hpos : ∑ x ∈ (directNeighbors k c).filter (fun x ↦ ¬ σ x ≠ σ c),
      isingSpin (σ x) * isingSpin (σ c) =
        ((k + 1 : ℝ) - (flippedNeighborCount k σ c : ℝ)) := by
    have hcard : ((directNeighbors k c).filter (fun x ↦ ¬ σ x ≠ σ c)).card =
        k + 1 - flippedNeighborCount k σ c := by
      have htot := Finset.card_filter_add_card_filter_not (s := directNeighbors k c)
        (fun x ↦ σ x ≠ σ c)
      rw [card_directNeighbors, ← flippedNeighborCount_def] at htot
      omega
    have hpos_term : ∀ x ∈ (directNeighbors k c).filter (fun x ↦ ¬ σ x ≠ σ c),
        isingSpin (σ x) * isingSpin (σ c) = (1 : ℝ) := by
      intro x hx
      have heq : σ x = σ c := not_not.mp (Finset.mem_filter.mp hx).2
      rw [heq, ← sq, isingSpin_sq]
    have hconst : ∑ x ∈ (directNeighbors k c).filter (fun x ↦ ¬ σ x ≠ σ c),
        isingSpin (σ x) * isingSpin (σ c) =
          (((directNeighbors k c).filter (fun x ↦ ¬ σ x ≠ σ c)).card : ℝ) := by
      rw [Finset.sum_congr rfl hpos_term, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle := flippedNeighborCount_le k σ c
    rw [hconst, hcard, Nat.cast_sub hle]
    push_cast
    ring
  rw [← hsplit, hneg, hpos]
  ring

/-- General position-dependent unit-ball energy equals `energyLevel` at center spin and flipped
neighbor count. -/
theorem ballEnergy_eq_energyLevel (k : ℕ) (J₁ J₂ : ℝ) (αFn : CayleyGroup k → ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    ballEnergy k J₁ J₂ αFn σ c =
      energyLevel k J₁ J₂ (αFn c) (σ c) (flippedNeighborCount k σ c) := by
  have h1 : (1 / 2 : ℝ) * J₁ * ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) =
      ((k + 1 : ℝ) / 2 - (flippedNeighborCount k σ c : ℝ)) * J₁ := by
    rw [sum_directNeighbors_isingSpin_mul]
    ring
  have hfilt : (unitBall k c).sym2.filter (fun p ↦ sym2Dist p = 2) =
      (directNeighbors k c).sym2.filter (fun p ↦ ¬ p.IsDiag) := by
    ext p
    simp only [Finset.mem_filter, mem_unitBall_sym2_dist_two_iff]
  have h2_sum_sq : (∑ x ∈ directNeighbors k c, isingSpin (σ x)) ^ 2 =
      ((k + 1 : ℝ) - 2 * (flippedNeighborCount k σ c : ℝ)) ^ 2 := by
    have hmul : isingSpin (σ c) * ∑ x ∈ directNeighbors k c, isingSpin (σ x) =
        ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsqc : isingSpin (σ c) ^ 2 = 1 := isingSpin_sq (σ c)
    calc (∑ x ∈ directNeighbors k c, isingSpin (σ x)) ^ 2
      _ = (isingSpin (σ c) * ∑ x ∈ directNeighbors k c, isingSpin (σ x)) ^ 2 := by
        rw [mul_pow, hsqc, one_mul]
      _ = ((k + 1 : ℝ) - 2 * (flippedNeighborCount k σ c : ℝ)) ^ 2 := by
        rw [hmul, sum_directNeighbors_isingSpin_mul]
  have h2 : ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p =
      (k * (k + 1) : ℝ) / 2 +
        2 * (flippedNeighborCount k σ c : ℝ) * ((flippedNeighborCount k σ c : ℝ) - k - 1) := by
    rw [hfilt]
    have hpow := two_mul_sum_sym2_offDiag_spinProd (directNeighbors k c) σ
    rw [card_directNeighbors, h2_sum_sq] at hpow
    push_cast at hpow
    linarith
  rw [ballEnergy_def, h1, h2, energyLevel_def]
  ring

/-- **Lemma 1** (`arXiv:2303.03045`, Sec. 2): under constant external field $\alpha$, every
unit-ball energy $U(\sigma_b)$ equals one of the $2(k + 2)$ spectral levels $U_{\pm, i}$. -/
theorem constFieldBallEnergy_eq_energyLevel (k : ℕ) (J₁ J₂ α : ℝ)
    (σ : CayleyGroup k → Bool) (c : CayleyGroup k) :
    constFieldBallEnergy k J₁ J₂ α σ c =
      energyLevel k J₁ J₂ α (σ c) (flippedNeighborCount k σ c) :=
  ballEnergy_eq_energyLevel k J₁ J₂ (fun _ ↦ α) σ c

/-- Realizability in Lemma 1: for any center $c$, spin $s \in \mathrm{Bool}$, and $i \le k + 1$,
there exists a configuration $\sigma$ with $\sigma(c) = s$, `flippedNeighborCount k σ c = i`,
and `constFieldBallEnergy k J₁ J₂ α σ c = energyLevel k J₁ J₂ α s i`. -/
theorem exists_config_constFieldBallEnergy_eq_energyLevel (k : ℕ) (J₁ J₂ α : ℝ)
    (c : CayleyGroup k) (s : Bool) {i : ℕ} (hi : i ≤ k + 1) :
    ∃ σ : CayleyGroup k → Bool,
      σ c = s ∧ flippedNeighborCount k σ c = i ∧
        constFieldBallEnergy k J₁ J₂ α σ c = energyLevel k J₁ J₂ α s i := by
  let S : Finset (CayleyGroup k) :=
    (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < i).image fun j ↦ c * cayleyGen k j
  have hinj : Function.Injective fun j : Fin (k + 1) ↦ c * cayleyGen k j :=
    fun j₁ j₂ h ↦ cayleyGen_inj.mp (mul_left_cancel h)
  have hScard : S.card = i := by
    rw [Finset.card_image_of_injective _ hinj]
    have heqv : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < i).card = i := by
      have hsub : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < i) =
          (Finset.range i).attach.map
            ⟨fun n ↦ (⟨n.1, by have := Finset.mem_range.mp n.2; omega⟩ : Fin (k + 1)),
              fun ⟨n₁, _⟩ ⟨n₂, _⟩ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj
          exact ⟨j.1, hj, Fin.ext rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact hn
      rw [hsub, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact heqv
  have hcS : c ∉ S := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨j, -, hj⟩
    exact cayleyGen_ne_one k j (mul_left_cancel (hj.trans (mul_one c).symm))
  have hSsub : S ⊆ directNeighbors k c := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, -, rfl⟩
    exact mem_directNeighbors_iff.mpr (cayleyTree_adj.mpr ⟨j, rfl⟩)
  let σ : CayleyGroup k → Bool := fun x ↦ if x ∈ S then !s else s
  have hσc : σ c = s := by simp [σ, hcS]
  have hfilt : (directNeighbors k c).filter (fun x ↦ σ x ≠ σ c) = S := by
    ext x
    simp only [Finset.mem_filter, hσc]
    constructor
    · rintro ⟨_, hx⟩
      by_contra hnot
      simp [σ, hnot] at hx
    · intro hx
      refine ⟨hSsub hx, ?_⟩
      simp [σ, hx]
  refine ⟨σ, hσc, ?_, ?_⟩
  · rw [flippedNeighborCount_def, hfilt, hScard]
  · rw [constFieldBallEnergy_eq_energyLevel, hσc, flippedNeighborCount_def, hfilt, hScard]

/-- **Equation (4)** (`arXiv:2303.03045`, Sec. 2) in relative Hamiltonian form: for configurations
$\sigma, \varphi$ agreeing outside a finite set,
$H(\sigma, \varphi) = \sum_{b \in M} (U(\sigma_b) - U(\varphi_b))$. -/
theorem competingRelativeHam_eq_finsum_constFieldBallEnergy (k : ℕ) (J₁ J₂ α : ℝ)
    {σ φ : CayleyGroup k → Bool} (hfin : {x : CayleyGroup k | σ x ≠ φ x}.Finite) :
    competingRelativeHam k J₁ J₂ α σ φ =
      ∑ᶠ c : CayleyGroup k,
        (constFieldBallEnergy k J₁ J₂ α σ c - constFieldBallEnergy k J₁ J₂ α φ c) := by
  classical
  let S : Finset (CayleyGroup k) := hfin.toFinset
  have hS : ∀ x : CayleyGroup k, x ∉ S → σ x = φ x := by
    intro x hx
    by_contra hne
    exact hx (hfin.mem_toFinset.mpr hne)
  let K : Finset (CayleyGroup k) := S ∪ S.biUnion (directNeighbors k)
  have hSK : S ⊆ K := Finset.subset_union_left
  have hN_K : ∀ u ∈ S, ∀ v : CayleyGroup k, (cayleyTree k).Adj u v → v ∈ K := fun u hu v huv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, mem_directNeighbors_iff.mpr huv⟩)
  have hball_eq : ∀ c ∉ K, ∀ x ∈ unitBall k c, σ x = φ x := by
    intro c hc x hx
    refine hS x ?_
    intro hxS
    rw [mem_unitBall_iff] at hx
    rcases Nat.lt_or_eq_of_le hx with h0 | h1
    · have hcx : c = x := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
      exact hc (hcx ▸ hSK hxS)
    · have hadj : (cayleyTree k).Adj x c := (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm
      exact hc (hN_K x hxS c hadj)
  have hball_zero : ∀ c ∉ K,
      constFieldBallEnergy k J₁ J₂ α σ c - constFieldBallEnergy k J₁ J₂ α φ c = 0 := by
    intro c hc
    have hag := hball_eq c hc
    have h_dn : ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) =
        ∑ x ∈ directNeighbors k c, isingSpin (φ x) * isingSpin (φ c) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hag x (Finset.mem_insert_of_mem hx), hag c (self_mem_unitBall k c)]
    have h_d2 : ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p =
        ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd φ p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      induction p using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_filter, Finset.mk_mem_sym2_iff] at hp
        simp only [sym2SpinProd_mk]
        rw [hag x hp.1.1, hag y hp.1.2]
    have hc_eq : σ c = φ c := hag c (self_mem_unitBall k c)
    rw [constFieldBallEnergy_def, constFieldBallEnergy_def, ballEnergy_def, ballEnergy_def,
      h_dn, h_d2, hc_eq, sub_self]
  have hf_ball :
      ∑ᶠ c : CayleyGroup k,
          (constFieldBallEnergy k J₁ J₂ α σ c - constFieldBallEnergy k J₁ J₂ α φ c) =
        ∑ c ∈ K, (constFieldBallEnergy k J₁ J₂ α σ c - constFieldBallEnergy k J₁ J₂ α φ c) := by
    refine finsum_eq_sum_of_support_subset _ fun c hc ↦ ?_
    by_contra hcK
    exact hc (hball_zero c hcK)
  have hf_ext : ∑ᶠ x : CayleyGroup k, (isingSpin (σ x) - isingSpin (φ x)) =
      ∑ x ∈ K, (isingSpin (σ x) - isingSpin (φ x)) := by
    refine finsum_eq_sum_of_support_subset _ fun x hx ↦ ?_
    by_contra hxK
    have hxS : x ∉ S := fun h ↦ hxK (hSK h)
    exact hx (by simp [hS x hxS])
  have he_supp : ∀ e : Sym2 (CayleyGroup k),
      (if e ∈ (cayleyTree k).edgeSet then sym2SpinProd σ e - sym2SpinProd φ e else 0) ≠ 0 →
        e ∈ K.sym2 := by
    intro e he
    by_cases hmem : e ∈ (cayleyTree k).edgeSet
    · simp only [hmem, ↓reduceIte, ne_eq, sub_eq_zero] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : (cayleyTree k).Adj u v := hmem
        simp only [sym2SpinProd_mk] at he
        have h_in_S : u ∈ S ∨ v ∈ S := by
          by_contra hnone
          push Not at hnone
          exact he (by rw [hS u hnone.1, hS v hnone.2])
        rw [Finset.mk_mem_sym2_iff]
        rcases h_in_S with hu | hv
        · exact ⟨hSK hu, hN_K u hu v hadj⟩
        · exact ⟨hN_K v hv u hadj.symm, hSK hv⟩
    · simp only [hmem, ↓reduceIte, ne_eq, not_true_eq_false] at he
  let E_K : Finset (Sym2 (CayleyGroup k)) := K.sym2.filter fun e ↦ e ∈ (cayleyTree k).edgeSet
  have hf_edge : ∑ᶠ e ∈ (cayleyTree k).edgeSet, (sym2SpinProd σ e - sym2SpinProd φ e) =
      ∑ e ∈ E_K, (sym2SpinProd σ e - sym2SpinProd φ e) := by
    have hsub : (Function.support fun e ↦
        if e ∈ (cayleyTree k).edgeSet then sym2SpinProd σ e - sym2SpinProd φ e else 0) ⊆
          (E_K : Set (Sym2 (CayleyGroup k))) := by
      intro e he
      have hK := he_supp e he
      by_cases hadj : e ∈ (cayleyTree k).edgeSet
      · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hK, hadj⟩)
      · simp [hadj] at he
    have hfun : (fun e : Sym2 (CayleyGroup k) ↦
        ∑ᶠ (_ : e ∈ (cayleyTree k).edgeSet), (sym2SpinProd σ e - sym2SpinProd φ e)) =
        fun e ↦ if e ∈ (cayleyTree k).edgeSet then sym2SpinProd σ e - sym2SpinProd φ e else 0 := by
      ext e
      by_cases h : e ∈ (cayleyTree k).edgeSet <;> simp [h]
    rw [hfun, finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [(Finset.mem_filter.mp he).2]
  have h1_sum : ∑ c ∈ K, (∑ x ∈ directNeighbors k c,
        (isingSpin (σ x) * isingSpin (σ c) - isingSpin (φ x) * isingSpin (φ c))) =
      2 * ∑ e ∈ E_K, (sym2SpinProd σ e - sym2SpinProd φ e) := by
    let g : CayleyGroup k → CayleyGroup k → ℝ := fun c x ↦
      isingSpin (σ x) * isingSpin (σ c) - isingSpin (φ x) * isingSpin (φ c)
    have h_pair_zero : ∀ c x : CayleyGroup k, (cayleyTree k).Adj c x → c ∉ K ∨ x ∉ K →
        g c x = 0 := by
      intro c x hadj hnot
      have hcS : c ∉ S := by
        intro hcS
        rcases hnot with hcK | hxK
        · exact hcK (hSK hcS)
        · exact hxK (hN_K c hcS x hadj)
      have hxS : x ∉ S := by
        intro hxS
        rcases hnot with hcK | hxK
        · exact hcK (hN_K x hxS c hadj.symm)
        · exact hxK (hSK hxS)
      simp [g, hS c hcS, hS x hxS]
    have h_rewrite : ∑ c ∈ K, ∑ x ∈ directNeighbors k c, g c x =
        ∑ c ∈ K, ∑ x ∈ K, if (cayleyTree k).Adj c x then g c x else 0 := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [← Finset.sum_filter]
      have hsub1 : ∑ x ∈ directNeighbors k c, g c x =
          ∑ x ∈ (directNeighbors k c).filter (· ∈ K), g c x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hxK : x ∈ K
        · simp [hxK]
        · simp [hxK, h_pair_zero c x (mem_directNeighbors_iff.mp hx) (Or.inr hxK)]
      have hset : (directNeighbors k c).filter (· ∈ K) =
          K.filter (fun x ↦ (cayleyTree k).Adj c x) := by
        ext x
        simp only [Finset.mem_filter, mem_directNeighbors_iff, and_comm]
      rw [hsub1, hset]
    rw [h_rewrite, ← Finset.sum_product']
    let adjPairs := (K ×ˢ K).filter fun p : CayleyGroup k × CayleyGroup k ↦
      (cayleyTree k).Adj p.1 p.2
    have hprod_filt : ∑ p ∈ K ×ˢ K, (if (cayleyTree k).Adj p.1 p.2 then g p.1 p.2 else 0) =
        ∑ p ∈ adjPairs, g p.1 p.2 := (Finset.sum_filter _ _).symm
    rw [hprod_filt]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := adjPairs) (t := E_K)
      (g := fun p : CayleyGroup k × CayleyGroup k ↦ s(p.1, p.2))
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rw [Finset.mem_filter, Finset.mk_mem_sym2_iff]
        exact ⟨hp.1, hp.2⟩)
      (fun p ↦ g p.1 p.2)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_filter, Finset.mk_mem_sym2_iff] at he
      have hadj : (cayleyTree k).Adj u v := he.2
      have huv : u ≠ v := hadj.ne
      have hfilt_eq : adjPairs.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [adjPairs, Finset.mem_filter, Finset.mem_product, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · left; exact ⟨rfl, rfl⟩
          · right; exact ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨he.1, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨he.1.symm, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt_eq, Finset.sum_pair (by intro h; exact huv (Prod.ext_iff.mp h).1)]
      simp only [g, sym2SpinProd_mk]
      ring
  let P2_K : Finset (Sym2 (CayleyGroup k)) :=
    (K.biUnion fun c ↦ (unitBall k c).sym2).filter fun p ↦ sym2Dist p = 2
  have hf_d2 : ∑ᶠ p ∈ {p : Sym2 (CayleyGroup k) | sym2Dist p = 2},
        (sym2SpinProd σ p - sym2SpinProd φ p) =
      ∑ p ∈ P2_K, (sym2SpinProd σ p - sym2SpinProd φ p) := by
    have hfun : (fun p : Sym2 (CayleyGroup k) ↦
        ∑ᶠ (_ : p ∈ {p : Sym2 (CayleyGroup k) | sym2Dist p = 2}),
          (sym2SpinProd σ p - sym2SpinProd φ p)) =
        fun p ↦ if sym2Dist p = 2 then sym2SpinProd σ p - sym2SpinProd φ p else 0 := by
      ext p
      by_cases h : sym2Dist p = 2 <;> simp [h]
    have hsub : (Function.support fun p ↦
        if sym2Dist p = 2 then sym2SpinProd σ p - sym2SpinProd φ p else 0) ⊆
          (P2_K : Set (Sym2 (CayleyGroup k))) := by
      intro p hp
      by_cases h2 : sym2Dist p = 2
      · simp only [Function.mem_support, h2, ↓reduceIte, ne_eq, sub_eq_zero] at hp
        obtain ⟨c, hc_mem, _⟩ := existsUnique_center_sym2Dist_two h2
        have hcK : c ∈ K := by
          induction p using Sym2.ind with
          | _ x y =>
            have h_in_S : x ∈ S ∨ y ∈ S := by
              by_contra hnone
              push Not at hnone
              exact hp (by simp [sym2SpinProd_mk, hS x hnone.1, hS y hnone.2])
            rw [Finset.mk_mem_sym2_iff, mem_unitBall_iff, mem_unitBall_iff] at hc_mem
            rcases h_in_S with hxS | hyS
            · rcases Nat.lt_or_eq_of_le hc_mem.1 with h0 | h1
              · have hcx : c = x := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
                exact hcx ▸ hSK hxS
              · exact hN_K x hxS c (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm
            · rcases Nat.lt_or_eq_of_le hc_mem.2 with h0 | h1
              · have hcy : c = y := (cayleyTree_connected k).dist_eq_zero_iff.mp (by omega)
                exact hcy ▸ hSK hyS
              · exact hN_K y hyS c (SimpleGraph.dist_eq_one_iff_adj.mp h1).symm
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨c, hcK, hc_mem⟩, h2⟩)
      · exact False.elim (hp (by simp [h2]))
    rw [hfun, finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [(Finset.mem_filter.mp hp).2]
  have h2_sum : ∑ c ∈ K, ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2,
        (sym2SpinProd σ p - sym2SpinProd φ p) =
      ∑ p ∈ P2_K, (sym2SpinProd σ p - sym2SpinProd φ p) := by
    rw [← Finset.sum_biUnion]
    · have hset : (K.biUnion fun c ↦ (unitBall k c).sym2.filter (fun p ↦ sym2Dist p = 2)) =
          P2_K := by
        ext p
        simp only [P2_K, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨fun ⟨c, hc, hp, hd⟩ ↦ ⟨⟨c, hc, hp⟩, hd⟩,
          fun ⟨⟨c, hc, hp⟩, hd⟩ ↦ ⟨c, hc, hp, hd⟩⟩
      rw [hset]
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rw [Finset.mem_filter] at hp1 hp2
        obtain ⟨c, _, hc_uniq⟩ := existsUnique_center_sym2Dist_two hp1.2
        exact hne ((hc_uniq c₁ hp1.1).trans (hc_uniq c₂ hp2.1).symm)
  rw [hf_ball, competingRelativeHam_def, hf_edge, hf_d2, hf_ext]
  simp only [constFieldBallEnergy_def, ballEnergy_def]
  have hsum_split :
      ∑ c ∈ K, ((1 / 2 : ℝ) * J₁ * ∑ x ∈ directNeighbors k c, isingSpin (σ x) * isingSpin (σ c) +
          J₂ * ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd σ p +
          α * isingSpin (σ c) -
        ((1 / 2 : ℝ) * J₁ * ∑ x ∈ directNeighbors k c, isingSpin (φ x) * isingSpin (φ c) +
          J₂ * ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2, sym2SpinProd φ p +
          α * isingSpin (φ c))) =
      (1 / 2 : ℝ) * J₁ * ∑ c ∈ K, ∑ x ∈ directNeighbors k c,
          (isingSpin (σ x) * isingSpin (σ c) - isingSpin (φ x) * isingSpin (φ c)) +
        J₂ * ∑ c ∈ K, ∑ p ∈ (unitBall k c).sym2 with sym2Dist p = 2,
          (sym2SpinProd σ p - sym2SpinProd φ p) +
        α * ∑ c ∈ K, (isingSpin (σ c) - isingSpin (φ c)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum_split, h1_sum, h2_sum]
  ring

end TreeDistanceTwoAndRelativeHam

section ParameterRegions

private lemma energyLevel_diff_spin (k : ℕ) (J₁ J₂ α : ℝ) (s : Bool) (i : ℕ) :
    energyLevel k J₁ J₂ α (!s) i - energyLevel k J₁ J₂ α s i =
      -2 * (isingSpin s * α) := by
  simp only [energyLevel_def, isingSpin_not]
  ring

private lemma energyLevel_diff_same (k : ℕ) (J₁ J₂ α : ℝ) (s : Bool) (i m : ℕ) :
    energyLevel k J₁ J₂ α s i - energyLevel k J₁ J₂ α s m =
      ((i : ℝ) - m) * (-J₁ + 2 * ((i : ℝ) + m - k - 1) * J₂) := by
  simp only [energyLevel_def]
  ring

private lemma isingSpin_mul_nonpos_iff (s : Bool) (α : ℝ) :
    isingSpin s * α ≤ 0 ↔ (if s then α ≤ 0 else 0 ≤ α) := by
  cases s <;> simp [isingSpin_true, isingSpin_false]

private lemma energyLevel_le_of_spin {k : ℕ} {J₁ J₂ α : ℝ} {s s' : Bool} {m i : ℕ}
    (hs : if s then α ≤ 0 else 0 ≤ α)
    (h_same : energyLevel k J₁ J₂ α s m ≤ energyLevel k J₁ J₂ α s i) :
    energyLevel k J₁ J₂ α s m ≤ energyLevel k J₁ J₂ α s' i := by
  rcases eq_or_ne s' s with rfl | hne
  · exact h_same
  · have hs'_eq : s' = !s := by cases s <;> cases s' <;> simp_all
    subst hs'_eq
    have hspin_le : energyLevel k J₁ J₂ α s i ≤ energyLevel k J₁ J₂ α (!s) i := by
      rw [← sub_nonneg, energyLevel_diff_spin]
      have := (isingSpin_mul_nonpos_iff s α).mpr hs
      linarith
    exact h_same.trans hspin_le

/-- Explicit characterization of $A_{\pm, 0}$ for all $k \ge 0$ (`main.tex` line 223). -/
theorem mem_paramRegion_zero_iff {k : ℕ} {s : Bool} {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion k s 0 ↔
      J.1 ≤ 0 ∧ J.1 + 2 * (k : ℝ) * J.2.1 ≤ 0 ∧ (if s then J.2.2 ≤ 0 else 0 ≤ J.2.2) := by
  rcases J with ⟨J₁, J₂, α⟩
  rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff (Nat.zero_le _)]
  constructor
  · intro hmin
    have hs : isingSpin s * α ≤ 0 := by
      have h0 := sub_nonneg.mpr (hmin (!s) 0 (Nat.zero_le _))
      rw [energyLevel_diff_spin] at h0
      linarith
    have h1 := sub_nonneg.mpr (hmin s 1 (by omega))
    rw [energyLevel_diff_same] at h1
    have hk1 := sub_nonneg.mpr (hmin s (k + 1) le_rfl)
    rw [energyLevel_diff_same] at hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨?_, ?_, (isingSpin_mul_nonpos_iff s α).mp hs⟩
    · have hk1' : ((k : ℝ) + 1) * (-J₁) ≥ 0 := by
        convert hk1 using 1
        push_cast
        ring
      nlinarith
    · have h1' : -J₁ - 2 * (k : ℝ) * J₂ ≥ 0 := by
        convert h1 using 1
        push_cast
        ring
      linarith
  · rintro ⟨hJ1, hJ12, hs⟩ s' i hi
    refine energyLevel_le_of_spin hs ?_
    rw [← sub_nonneg, energyLevel_diff_same]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · simp only [Nat.cast_zero, sub_zero, add_zero]
      have hdiff : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hterm : 0 ≤ -J₁ + 2 * ((i : ℝ) - k - 1) * J₂ := by
        have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi_pos
        have hi_le : (i : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hi
        by_cases hJ2 : 0 ≤ J₂
        · have hbase : 0 ≤ -J₁ - 2 * (k : ℝ) * J₂ := by linarith
          nlinarith
        · have hJ2_neg : J₂ ≤ 0 := by linarith
          nlinarith [show (i : ℝ) - k - 1 ≤ 0 by linarith]
      exact mul_nonneg hdiff hterm

/-- Explicit characterization of $A_{\pm, m}$ for $1 \le m \le k$ (`main.tex` line 224–225). -/
theorem mem_paramRegion_middle_iff {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) {s : Bool}
    {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion k s m ↔
      0 ≤ J.2.1 ∧
        2 * (2 * (m : ℝ) - k - 2) * J.2.1 ≤ J.1 ∧
        J.1 ≤ 2 * (2 * (m : ℝ) - k) * J.2.1 ∧
        (if s then J.2.2 ≤ 0 else 0 ≤ J.2.2) := by
  rcases J with ⟨J₁, J₂, α⟩
  have hm_le : m ≤ k + 1 := by omega
  rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff hm_le]
  constructor
  · intro hmin
    have hs : isingSpin s * α ≤ 0 := by
      have h0 := sub_nonneg.mpr (hmin (!s) m hm_le)
      rw [energyLevel_diff_spin] at h0
      linarith
    have hsucc := sub_nonneg.mpr (hmin s (m + 1) (by omega))
    rw [energyLevel_diff_same] at hsucc
    have hpred := sub_nonneg.mpr (hmin s (m - 1) (by omega))
    rw [energyLevel_diff_same] at hpred
    have h1 : J₁ ≤ 2 * (2 * (m : ℝ) - k) * J₂ := by
      have h' : -J₁ + 2 * (2 * (m : ℝ) - k) * J₂ ≥ 0 := by
        convert hsucc using 1
        push_cast
        ring
      linarith
    have h2 : 2 * (2 * (m : ℝ) - k - 2) * J₂ ≤ J₁ := by
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1]
        norm_num
      have h' : -((-J₁ + 2 * (2 * (m : ℝ) - k - 2) * J₂)) ≥ 0 := by
        convert hpred using 1
        rw [hm_cast]
        ring
      linarith
    exact ⟨by linarith, h2, h1, (isingSpin_mul_nonpos_iff s α).mp hs⟩
  · rintro ⟨hJ2, hlow, hhigh, hs⟩ s' i hi
    refine energyLevel_le_of_spin hs ?_
    rw [← sub_nonneg, energyLevel_diff_same]
    rcases le_or_gt m i with hmi | him
    · rcases eq_or_lt_of_le hmi with rfl | hlt
      · simp
      · have hdiff : (0 : ℝ) ≤ (i : ℝ) - m := by
          have : (m : ℝ) ≤ i := by exact_mod_cast hmi
          linarith
        have hinc : 2 * (m : ℝ) - k ≤ (i : ℝ) + m - k - 1 := by
          have : (m : ℝ) + 1 ≤ i := by exact_mod_cast hlt
          linarith
        have hterm : 0 ≤ -J₁ + 2 * ((i : ℝ) + m - k - 1) * J₂ := by nlinarith
        exact mul_nonneg hdiff hterm
    · have hdiff : (i : ℝ) - m ≤ 0 := by
        have : (i : ℝ) ≤ m := by exact_mod_cast him.le
        linarith
      have hdec : (i : ℝ) + m - k - 1 ≤ 2 * (m : ℝ) - k - 2 := by
        have : (i : ℝ) + 1 ≤ m := by exact_mod_cast him
        linarith
      have hterm : -J₁ + 2 * ((i : ℝ) + m - k - 1) * J₂ ≤ 0 := by nlinarith
      exact mul_nonneg_of_nonpos_of_nonpos hdiff hterm

/-- Explicit characterization of $A_{\pm, k + 1}$ for all $k \ge 0$ (`main.tex` line 226). -/
theorem mem_paramRegion_succ_iff {k : ℕ} {s : Bool} {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion k s (k + 1) ↔
      0 ≤ J.1 ∧ 0 ≤ J.1 - 2 * (k : ℝ) * J.2.1 ∧ (if s then J.2.2 ≤ 0 else 0 ≤ J.2.2) := by
  rcases J with ⟨J₁, J₂, α⟩
  rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff le_rfl]
  constructor
  · intro hmin
    have hs : isingSpin s * α ≤ 0 := by
      have h0 := sub_nonneg.mpr (hmin (!s) (k + 1) le_rfl)
      rw [energyLevel_diff_spin] at h0
      linarith
    have hk := sub_nonneg.mpr (hmin s k (by omega))
    rw [energyLevel_diff_same] at hk
    have h0 := sub_nonneg.mpr (hmin s 0 (Nat.zero_le _))
    rw [energyLevel_diff_same] at h0
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hJ1 : 0 ≤ J₁ := by
      have h0' : ((k : ℝ) + 1) * J₁ ≥ 0 := by
        convert h0 using 1
        push_cast
        ring
      nlinarith
    have hJ12 : 0 ≤ J₁ - 2 * (k : ℝ) * J₂ := by
      convert hk using 1
      push_cast
      ring
    exact ⟨hJ1, hJ12, (isingSpin_mul_nonpos_iff s α).mp hs⟩
  · rintro ⟨hJ1, hJ12, hs⟩ s' i hi
    refine energyLevel_le_of_spin hs ?_
    rw [← sub_nonneg, energyLevel_diff_same]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp
    · have hfac : ((i : ℝ) - ↑(k + 1)) * (-J₁ + 2 * ((i : ℝ) + ↑(k + 1) - k - 1) * J₂) =
          (((k : ℝ) + 1) - i) * (J₁ - 2 * (i : ℝ) * J₂) := by
        push_cast
        ring
      rw [hfac]
      have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      have hdiff : 0 ≤ ((k : ℝ) + 1) - i := by linarith
      have hterm : 0 ≤ J₁ - 2 * (i : ℝ) * J₂ := by
        by_cases hJ2 : 0 ≤ J₂
        · nlinarith
        · have hJ2_neg : J₂ ≤ 0 := by linarith
          have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          nlinarith
      exact mul_nonneg hdiff hterm

/-- Complete covering of $\mathbb{R}^3$ by parameter regions $A_{\pm, i}$ (`main.tex` line 227). -/
theorem iUnion_paramRegion_eq_univ (k : ℕ) :
    (⋃ m ≤ k + 1, paramRegion k true m ∪ paramRegion k false m) = Set.univ := by
  ext J
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true, exists_prop]
  let S := (Finset.univ : Finset (Bool × Fin (k + 2))).image
    fun p ↦ energyLevel k J.1 J.2.1 J.2.2 p.1 p.2.1
  have hne : S.Nonempty := (Finset.univ_nonempty).image _
  obtain ⟨p, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hne)
  have hle : ∀ (s' : Bool) (i : ℕ), i ≤ k + 1 →
      energyLevel k J.1 J.2.1 J.2.2 p.1 p.2.1 ≤ energyLevel k J.1 J.2.1 J.2.2 s' i := by
    intro s' i hi
    rw [hmin]
    exact Finset.min'_le S _
      (Finset.mem_image.mpr ⟨(s', ⟨i, by omega⟩), Finset.mem_univ _, rfl⟩)
  refine ⟨p.2.1, by omega, ?_⟩
  cases hs : p.1
  · right
    rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff (by omega)]
    rw [hs] at hle
    exact hle
  · left
    rw [mem_paramRegion_iff, energyLevel_eq_minEnergyLevel_iff (by omega)]
    rw [hs] at hle
    exact hle

/-- Explicit characterization of $A_{+, 0}$ for $k = 2$. -/
theorem paramRegion_two_true_zero {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 true 0 ↔ J.1 ≤ 0 ∧ J.1 + 4 * J.2.1 ≤ 0 ∧ J.2.2 ≤ 0 := by
  rw [mem_paramRegion_zero_iff]
  norm_num

/-- Explicit characterization of $A_{-, 0}$ for $k = 2$. -/
theorem paramRegion_two_false_zero {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 false 0 ↔ J.1 ≤ 0 ∧ J.1 + 4 * J.2.1 ≤ 0 ∧ 0 ≤ J.2.2 := by
  rw [mem_paramRegion_zero_iff]
  norm_num

/-- Explicit characterization of $A_{+, 1}$ for $k = 2$. -/
theorem paramRegion_two_true_one {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 true 1 ↔ J.1 ≤ 0 ∧ 0 ≤ J.1 + 4 * J.2.1 ∧ J.2.2 ≤ 0 := by
  rw [mem_paramRegion_middle_iff (k := 2) (m := 1) le_rfl (by omega)]
  norm_num
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h2, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h1, h3⟩

/-- Explicit characterization of $A_{-, 1}$ for $k = 2$. -/
theorem paramRegion_two_false_one {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 false 1 ↔ J.1 ≤ 0 ∧ 0 ≤ J.1 + 4 * J.2.1 ∧ 0 ≤ J.2.2 := by
  rw [mem_paramRegion_middle_iff (k := 2) (m := 1) le_rfl (by omega)]
  norm_num
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h2, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h1, h3⟩

/-- Explicit characterization of $A_{+, 2}$ for $k = 2$. -/
theorem paramRegion_two_true_two {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 true 2 ↔ 0 ≤ J.1 ∧ J.1 - 4 * J.2.1 ≤ 0 ∧ J.2.2 ≤ 0 := by
  have h := mem_paramRegion_middle_iff (k := 2) (m := 2) (by omega) le_rfl (s := true) (J := J)
  norm_num at h
  rw [mem_paramRegion_iff, h]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1, by linarith, h3⟩

/-- Explicit characterization of $A_{-, 2}$ for $k = 2$. -/
theorem paramRegion_two_false_two {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 false 2 ↔ 0 ≤ J.1 ∧ J.1 - 4 * J.2.1 ≤ 0 ∧ 0 ≤ J.2.2 := by
  have h := mem_paramRegion_middle_iff (k := 2) (m := 2) (by omega) le_rfl (s := false) (J := J)
  norm_num at h
  rw [mem_paramRegion_iff, h]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h1, by linarith, h3⟩

/-- Explicit characterization of $A_{+, 3}$ for $k = 2$. -/
theorem paramRegion_two_true_three {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 true 3 ↔ 0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧ J.2.2 ≤ 0 := by
  rw [mem_paramRegion_succ_iff]
  norm_num

/-- Explicit characterization of $A_{-, 3}$ for $k = 2$. -/
theorem paramRegion_two_false_three {J : ℝ × ℝ × ℝ} :
    J ∈ paramRegion 2 false 3 ↔ 0 ≤ J.1 ∧ 0 ≤ J.1 - 4 * J.2.1 ∧ 0 ≤ J.2.2 := by
  rw [mem_paramRegion_succ_iff]
  norm_num

/-- For every $k$ and every $i, j \le k + 1$, $A_{+, i} \cap A_{-, j} \subseteq \{\alpha = 0\}$. -/
theorem paramRegion_true_inter_false_subset_alpha_zero {k i j : ℕ} (hi : i ≤ k + 1)
    (hj : j ≤ k + 1) {J : ℝ × ℝ × ℝ}
    (hmem : J ∈ paramRegion k true i ∩ paramRegion k false j) : J.2.2 = 0 := by
  have h1 : energyLevel k J.1 J.2.1 J.2.2 true i ≤ energyLevel k J.1 J.2.1 J.2.2 false i :=
    (energyLevel_eq_minEnergyLevel_iff hi).mp (mem_paramRegion_iff.mp hmem.1) false i hi
  have h2 : energyLevel k J.1 J.2.1 J.2.2 false j ≤ energyLevel k J.1 J.2.1 J.2.2 true j :=
    (energyLevel_eq_minEnergyLevel_iff hj).mp (mem_paramRegion_iff.mp hmem.2) true j hj
  have h1' := energyLevel_diff_spin k J.1 J.2.1 J.2.2 true i
  have h2' := energyLevel_diff_spin k J.1 J.2.1 J.2.2 false j
  simp only [isingSpin_true, isingSpin_false, Bool.not_true, Bool.not_false,
    one_mul, neg_one_mul] at h1' h2'
  linarith

end ParameterRegions

section MainGroundStateTheorems

/-- Every ground state under nonzero constant external field $\alpha \ne 0$ is
translation-invariant (constant). -/
theorem IsGroundState.isTransInvariant_of_ne_zero {k : ℕ} {J₁ J₂ α : ℝ} (hα : α ≠ 0)
    {φ : CayleyGroup k → Bool} (hgs : IsGroundState k J₁ J₂ α φ) :
    IsTransInvariant φ := by
  rw [isTransInvariant_iff_const]
  refine ⟨φ 1, funext fun x ↦ ?_⟩
  by_contra hne
  have h1 : (J₁, J₂, α) ∈ paramRegion k (φ 1) (flippedNeighborCount k φ 1) := by
    rw [mem_paramRegion_iff, ← constFieldBallEnergy_eq_energyLevel]
    exact hgs 1
  have hx : (J₁, J₂, α) ∈ paramRegion k (φ x) (flippedNeighborCount k φ x) := by
    rw [mem_paramRegion_iff, ← constFieldBallEnergy_eq_energyLevel]
    exact hgs x
  cases h0 : φ 1 <;> cases h2 : φ x
  · exact hne (h2.trans h0.symm)
  · rw [h0] at h1
    rw [h2] at hx
    exact hα (paramRegion_true_inter_false_subset_alpha_zero
      (flippedNeighborCount_le k φ x) (flippedNeighborCount_le k φ 1) ⟨hx, h1⟩)
  · rw [h0] at h1
    rw [h2] at hx
    exact hα (paramRegion_true_inter_false_subset_alpha_zero
      (flippedNeighborCount_le k φ 1) (flippedNeighborCount_le k φ x) ⟨h1, hx⟩)
  · exact hne (h2.trans h0.symm)

/-- Constant $+1$ configuration is a ground state iff $(J_1, J_2, \alpha) \in A_{+, 0}$. -/
theorem const_true_isGroundState_iff (k : ℕ) (J₁ J₂ α : ℝ) :
    IsGroundState k J₁ J₂ α (fun _ ↦ true) ↔ (J₁, J₂, α) ∈ paramRegion k true 0 := by
  constructor
  · intro hgs
    have h1 := hgs 1
    rw [constFieldBallEnergy_eq_energyLevel] at h1
    have hcnt : flippedNeighborCount k (fun _ : CayleyGroup k ↦ true) 1 = 0 := by
      simp [flippedNeighborCount_def]
    simpa [hcnt, mem_paramRegion_iff] using h1
  · intro hmem c
    have hcnt : flippedNeighborCount k (fun _ : CayleyGroup k ↦ true) c = 0 := by
      simp [flippedNeighborCount_def]
    rw [constFieldBallEnergy_eq_energyLevel, hcnt]
    exact mem_paramRegion_iff.mp hmem

/-- Constant $-1$ configuration is a ground state iff $(J_1, J_2, \alpha) \in A_{-, 0}$. -/
theorem const_false_isGroundState_iff (k : ℕ) (J₁ J₂ α : ℝ) :
    IsGroundState k J₁ J₂ α (fun _ ↦ false) ↔ (J₁, J₂, α) ∈ paramRegion k false 0 := by
  constructor
  · intro hgs
    have h1 := hgs 1
    rw [constFieldBallEnergy_eq_energyLevel] at h1
    have hcnt : flippedNeighborCount k (fun _ : CayleyGroup k ↦ false) 1 = 0 := by
      simp [flippedNeighborCount_def]
    simpa [hcnt, mem_paramRegion_iff] using h1
  · intro hmem c
    have hcnt : flippedNeighborCount k (fun _ : CayleyGroup k ↦ false) c = 0 := by
      simp [flippedNeighborCount_def]
    rw [constFieldBallEnergy_eq_energyLevel, hcnt]
    exact mem_paramRegion_iff.mp hmem

/-- Exact ground-state characterization when $\alpha \ne 0$: $\varphi$ is a ground state iff it
is either all-$+1$ with $(J_1, J_2, \alpha) \in A_{+, 0}$ or all-$-1$ with
$(J_1, J_2, \alpha) \in A_{-, 0}$. -/
theorem isGroundState_iff_of_ne_zero {k : ℕ} {J₁ J₂ α : ℝ} (hα : α ≠ 0)
    {φ : CayleyGroup k → Bool} :
    IsGroundState k J₁ J₂ α φ ↔
      (φ = (fun _ ↦ true) ∧ (J₁, J₂, α) ∈ paramRegion k true 0) ∨
        (φ = (fun _ ↦ false) ∧ (J₁, J₂, α) ∈ paramRegion k false 0) := by
  constructor
  · intro hgs
    obtain ⟨b, rfl⟩ := isTransInvariant_iff_const.mp (hgs.isTransInvariant_of_ne_zero hα)
    cases b
    · right
      exact ⟨rfl, (const_false_isGroundState_iff k J₁ J₂ α).mp hgs⟩
    · left
      exact ⟨rfl, (const_true_isGroundState_iff k J₁ J₂ α).mp hgs⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (const_true_isGroundState_iff k J₁ J₂ α).mpr h
    · exact (const_false_isGroundState_iff k J₁ J₂ α).mpr h

private lemma isWeaklyPeriodic_of_isGroupPeriodic {k : ℕ}
    {H : Subgroup (CayleyGroup k)} [hN : H.Normal] {φ : CayleyGroup k → Bool}
    (hper : IsGroupPeriodic H φ) : IsWeaklyPeriodic H φ := by
  refine ⟨fun _ q ↦ φ (Quotient.out q), fun x _ ↦ ?_⟩
  let q : CayleyGroup k ⧸ H := QuotientGroup.mk x
  have hq : (QuotientGroup.mk x : CayleyGroup k ⧸ H) = QuotientGroup.mk (Quotient.out q) :=
    (QuotientGroup.out_eq' q).symm
  rw [QuotientGroup.eq] at hq
  have hconj : x * (x⁻¹ * Quotient.out q) * x⁻¹ ∈ H := hN.conj_mem _ hq x
  have hmem : x * (Quotient.out q)⁻¹ ∈ H := by
    have h1 : Quotient.out q * x⁻¹ ∈ H := by simpa [mul_assoc] using hconj
    simpa [mul_inv_rev] using H.inv_mem h1
  calc φ x = φ ((x * (Quotient.out q)⁻¹) * Quotient.out q) := by simp [mul_assoc]
    _ = φ (Quotient.out q) := hper _ hmem _

private lemma isTransInvariant_of_weaklyPeriodic {J₁ J₂ α : ℝ} (hα : α ≠ 0)
    {A : Set (Fin 3)} {φ : CayleyGroup 2 → Bool}
    (hwp : IsWeaklyPeriodic (paritySubgroup 2 A) φ)
    (hgs : IsGroundState 2 J₁ J₂ α φ) :
    IsTransInvariant φ := by
  obtain ⟨f, hf⟩ := hwp
  rw [isTransInvariant_iff_const]
  refine ⟨φ 1, funext fun x ↦ ?_⟩
  by_contra hne
  have hx : x ≠ 1 := fun h ↦ hne (congrArg φ h)
  have h1 : (J₁, J₂, α) ∈ paramRegion 2 (φ 1) (flippedNeighborCount 2 φ 1) := by
    rw [mem_paramRegion_iff, ← constFieldBallEnergy_eq_energyLevel]
    exact hgs 1
  have hfx : (J₁, J₂, α) ∈ paramRegion 2
      (f (QuotientGroup.mk (cayleyPred hx)) (QuotientGroup.mk x))
      (flippedNeighborCount 2 φ x) := by
    rw [← hf x hx, mem_paramRegion_iff, ← constFieldBallEnergy_eq_energyLevel]
    exact hgs x
  cases h0 : φ 1 <;>
    cases h2 : f (QuotientGroup.mk (cayleyPred hx)) (QuotientGroup.mk x)
  · exact hne ((hf x hx).trans (h2.trans h0.symm))
  · rw [h0] at h1
    rw [h2] at hfx
    exact hα (paramRegion_true_inter_false_subset_alpha_zero
      (flippedNeighborCount_le 2 φ x) (flippedNeighborCount_le 2 φ 1) ⟨hfx, h1⟩)
  · rw [h0] at h1
    rw [h2] at hfx
    exact hα (paramRegion_true_inter_false_subset_alpha_zero
      (flippedNeighborCount_le 2 φ 1) (flippedNeighborCount_le 2 φ x) ⟨h1, hfx⟩)
  · exact hne ((hf x hx).trans (h2.trans h0.symm))

/-- **Theorem 1** (`arXiv:2303.03045`, Sec. 2): for $k = 2$ and $\alpha \ne 0$:
1.(i) on $A_{+, 0}$, $\varphi \equiv +1$ is a translation-invariant ground state;
1.(ii) on $A_{-, 0}$, $\varphi \equiv -1$ is a translation-invariant ground state;
2. every $H_A$-periodic ground state is translation-invariant. -/
theorem theorem1_const_field {J₁ J₂ α : ℝ} (hα : α ≠ 0) :
    ((J₁, J₂, α) ∈ paramRegion 2 true 0 →
      IsGroundState 2 J₁ J₂ α (fun _ ↦ true) ∧
        IsTransInvariant (fun _ : CayleyGroup 2 ↦ true)) ∧
    ((J₁, J₂, α) ∈ paramRegion 2 false 0 →
      IsGroundState 2 J₁ J₂ α (fun _ ↦ false) ∧
        IsTransInvariant (fun _ : CayleyGroup 2 ↦ false)) ∧
    (∀ (A : Set (Fin 3)) (φ : CayleyGroup 2 → Bool),
      IsGroupPeriodic (paritySubgroup 2 A) φ →
        IsGroundState 2 J₁ J₂ α φ → IsTransInvariant φ) :=
  ⟨fun h ↦ ⟨(const_true_isGroundState_iff 2 J₁ J₂ α).mpr h, isTransInvariant_const 2 true⟩,
   fun h ↦ ⟨(const_false_isGroundState_iff 2 J₁ J₂ α).mpr h, isTransInvariant_const 2 false⟩,
   fun A φ hper hgs ↦
     isTransInvariant_of_weaklyPeriodic hα
       (isWeaklyPeriodic_of_isGroupPeriodic (H := paritySubgroup 2 A) (φ := φ) hper) hgs⟩

/-- **Theorem 2** (`arXiv:2303.03045`, Sec. 2): for $k = 2$ and $\alpha \ne 0$, every $H_A$-weakly
periodic ground state is translation-invariant. -/
theorem theorem2_weakly_periodic_groundStates {J₁ J₂ α : ℝ} (hα : α ≠ 0)
    {A : Set (Fin 3)} {φ : CayleyGroup 2 → Bool}
    (hwp : IsWeaklyPeriodic (paritySubgroup 2 A) φ)
    (hgs : IsGroundState 2 J₁ J₂ α φ) :
    IsTransInvariant φ :=
  isTransInvariant_of_weaklyPeriodic hα hwp hgs

/-- **Theorem 3** (`arXiv:2303.03045`, Sec. 2): for any $\alpha \ne 0$ and any $k$, a configuration
is a ground state if and only if it is a translation-invariant ground state. -/
theorem theorem3_groundState_iff_transInvariant {k : ℕ} {J₁ J₂ α : ℝ} (hα : α ≠ 0)
    (φ : CayleyGroup k → Bool) :
    IsGroundState k J₁ J₂ α φ ↔ IsTransInvariant φ ∧ IsGroundState k J₁ J₂ α φ :=
  ⟨fun h ↦ ⟨h.isTransInvariant_of_ne_zero hα, h⟩, fun h ↦ h.2⟩

/-- Intended-domain non-vacuity witness for Theorems 1–3 on $\Gamma^2$: concrete parameters
$(-2, -1, -1) \in A_{+, 0}$ and $(-2, -1, 1) \in A_{-, 0}$ with $\alpha \ne 0$, nontrivial
index-$2$ parity subgroup $H_{\{0\}}$, and translation-invariant ground states. -/
theorem exists_groundState_constField_witnesses :
    ((-2 : ℝ), -1, -1) ∈ paramRegion 2 true 0 ∧
      (-1 : ℝ) ≠ 0 ∧
      ((-2 : ℝ), -1, 1) ∈ paramRegion 2 false 0 ∧
      (1 : ℝ) ≠ 0 ∧
      (paritySubgroup 2 ({0} : Set (Fin 3))).index = 2 ∧
      IsGroupPeriodic (paritySubgroup 2 ({0} : Set (Fin 3))) (fun _ ↦ true) ∧
      IsWeaklyPeriodic (paritySubgroup 2 ({0} : Set (Fin 3))) (fun _ ↦ true) ∧
      IsGroundState 2 (-2) (-1) (-1) (fun _ ↦ true) ∧
      IsGroundState 2 (-2) (-1) 1 (fun _ ↦ false) := by
  have hpos : ((-2 : ℝ), -1, -1) ∈ paramRegion 2 true 0 := by
    rw [paramRegion_two_true_zero]
    norm_num
  have hneg : ((-2 : ℝ), -1, 1) ∈ paramRegion 2 false 0 := by
    rw [paramRegion_two_false_zero]
    norm_num
  exact ⟨hpos, by norm_num, hneg, by norm_num,
    index_paritySubgroup_of_nonempty (Set.singleton_nonempty (0 : Fin 3)),
    (isTransInvariant_const 2 true).isGroupPeriodic _,
    (isTransInvariant_const 2 true).isWeaklyPeriodic _,
    (const_true_isGroundState_iff 2 (-2) (-1) (-1)).mpr hpos,
    (const_false_isGroundState_iff 2 (-2) (-1) 1).mpr hneg⟩

end MainGroundStateTheorems

end Papers.arxiv_2303_03045
