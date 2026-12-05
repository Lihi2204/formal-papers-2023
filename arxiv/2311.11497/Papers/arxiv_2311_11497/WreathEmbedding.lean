module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Demirhan, Jacob Miller, Yixu Qiu,
   Thomas J. Tucker, Zheng Zhu, "Transitive and non-transitive subgroups of permutation groups",
   arXiv:2311.11497 (v1), https://arxiv.org/abs/2311.11497v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.GroupTheory.Perm.Imprimitivity

/-!
# Wreath Product Embeddings of Transitive Permutation Groups

This module formalizes Section 3 of Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, and
Zheng Zhu, *"Transitive and non-transitive subgroups of permutation groups"*
(`arXiv:2311.11497v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11497.smul_orbit_eq_orbit_smul` and
  `Papers.arxiv_2311_11497.card_orbit_eq_of_normal_of_isPretransitive`: orbits of a normal
  subgroup of a transitive permutation group are permuted transitively by the ambient group and
  therefore all have the same cardinality.
- `Papers.arxiv_2311_11497.PermWreath`, `Papers.arxiv_2311_11497.permWreathToPerm`,
  `Papers.arxiv_2311_11497.permWreathToPerm_injective`,
  `Papers.arxiv_2311_11497.mem_range_permWreathToPerm_iff`,
  `Papers.arxiv_2311_11497.wreathTopProj`, `Papers.arxiv_2311_11497.wreathCoordProj`,
  `Papers.arxiv_2311_11497.wreathKerCoordHom`, and
  `Papers.arxiv_2311_11497.wreathBlockImage`: the permutation wreath product
  $S_m \wr S_n$, its imprimitive permutation representation on $\mathrm{Fin}\,m \times
  \mathrm{Fin}\,n$, the top projection $p_1$, coordinate projections $\pi_i$, and block images.
- `Papers.arxiv_2311_11497.exists_wreath_embedding_of_normal_nonTransitive` and
  `Papers.arxiv_2311_11497.exists_wreath_embedding_counterexample_of_not_normal`: for primes
  $p < q$, any transitive subgroup $G \le S_{pq}$ containing a transitive normal subgroup $N_1$
  and a non-transitive normal subgroup $N_2$ of equal order embeds into $S_p \wr S_q$ with $N_1$
  acting transitively on $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$, $N_2$ mapping into $\ker(p_1)$,
  and each coordinate image $\pi_i(\theta(N_2))$ acting transitively on $\mathrm{Fin}\,q$; without
  normality of $N_2$, the embedding conclusion fails.

## Source correspondence

- Lemma 3.1: `Papers.arxiv_2311_11497.smul_orbit_eq_orbit_smul` and
  `Papers.arxiv_2311_11497.card_orbit_eq_of_normal_of_isPretransitive`.
- Wreath product definitions ($S_m \wr S_n$, $p_1$, $\pi_i$):
  `Papers.arxiv_2311_11497.PermWreath`, `Papers.arxiv_2311_11497.permWreathToPerm`,
  `Papers.arxiv_2311_11497.permWreathToPerm_injective`,
  `Papers.arxiv_2311_11497.mem_range_permWreathToPerm_iff`,
  `Papers.arxiv_2311_11497.wreathTopProj`, `Papers.arxiv_2311_11497.wreathCoordProj`,
  `Papers.arxiv_2311_11497.wreathKerCoordHom`, and
  `Papers.arxiv_2311_11497.wreathBlockImage`.
- Proposition 3.1:
  `Papers.arxiv_2311_11497.exists_wreath_embedding_of_normal_nonTransitive`.

## Formalization Notes

In `arXiv:2311.11497v1`, Proposition 3.1 omits the hypothesis that $N_2$ is
normal in $G$ from its statement, while its proof invokes Lemma 3.1 on $N_2$.
The counterexample without normality of $N_2$ is formalized in
`Papers.arxiv_2311_11497.exists_wreath_embedding_counterexample_of_not_normal`, and the
repaired statement assuming `[N₂.Normal]` is formalized in
`Papers.arxiv_2311_11497.exists_wreath_embedding_of_normal_nonTransitive`.
-/

@[expose] public section

namespace Papers.arxiv_2311_11497

open scoped Pointwise

/-! ### Orbits of Normal Subgroups -/

/-- Translating an orbit of a normal subgroup `N` of `G` by an element `g : G` yields the orbit of
`g • a` under `N`. -/
theorem smul_orbit_eq_orbit_smul {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (N : Subgroup G) [N.Normal] (g : G) (a : Fin n) :
    (g : Equiv.Perm (Fin n)) '' (MulAction.orbit N a : Set (Fin n)) =
      (MulAction.orbit N (g • a) : Set (Fin n)) := by
  ext x
  simp only [Set.mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨y, ⟨h, rfl⟩, rfl⟩
    refine ⟨⟨g * (h : G) * g⁻¹, ‹N.Normal›.conj_mem h h.2 g⟩, ?_⟩
    change (g * (h : G) * g⁻¹) • (g • a) = g • ((h : G) • a)
    rw [mul_smul, mul_smul, inv_smul_smul]
  · rintro ⟨h, rfl⟩
    refine ⟨(⟨g⁻¹ * (h : G) * g, ‹N.Normal›.conj_mem' h h.2 g⟩ : N) • a, ⟨_, rfl⟩, ?_⟩
    change g • ((g⁻¹ * (h : G) * g) • a) = (h : G) • (g • a)
    rw [mul_smul, mul_smul, smul_inv_smul]

/-- Every orbit of a normal subgroup `N` of a transitive subgroup `G ≤ Equiv.Perm (Fin n)` has
the same cardinality. -/
theorem card_orbit_eq_of_normal_of_isPretransitive {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : MulAction.IsPretransitive G (Fin n))
    (N : Subgroup G) [N.Normal] (a b : Fin n) :
    Nat.card (MulAction.orbit N a) = Nat.card (MulAction.orbit N b) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G a b
  rw [← smul_orbit_eq_orbit_smul G N g a]
  exact (Nat.card_image_of_injective (g : Equiv.Perm (Fin n)).injective _).symm

/-! ### Permutation Wreath Products and Projections -/

/-- The permutation wreath product $S_m \wr S_n$, realized via `TauCeti.WreathProduct`. -/
abbrev PermWreath (m n : ℕ) := TauCeti.WreathProduct (Equiv.Perm (Fin n)) (Fin m)

/-- The imprimitive permutation representation of $S_m \wr S_n$ on `Fin m × Fin n`. -/
def permWreathToPerm (m n : ℕ) : PermWreath m n →* Equiv.Perm (Fin m × Fin n) :=
  TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin n)) (Fin m) (Fin n)

/-- Evaluation of `permWreathToPerm` on an element of `Fin m × Fin n`. -/
@[simp, grind =]
theorem permWreathToPerm_apply (m n : ℕ) (w : PermWreath m n) (x : Fin m × Fin n) :
    permWreathToPerm m n w x = (w.right x.1, w.left (w.right x.1) x.2) :=
  TauCeti.WreathProduct.imprimitiveToPerm_apply (Equiv.Perm (Fin n)) (Fin m) (Fin n) w x

/-- For positive inner degree `n`, the imprimitive action of $S_m \wr S_n$ on `Fin m × Fin n` is
injective. -/
theorem permWreathToPerm_injective (m n : ℕ) [NeZero n] :
    Function.Injective (permWreathToPerm m n) :=
  TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm (Fin n)) (Fin m) (Fin n)

/-- A permutation of `Fin m × Fin n` lies in the range of `permWreathToPerm` if and only if it
preserves the partition into fibres `{i} × Fin n`. -/
theorem mem_range_permWreathToPerm_iff (m n : ℕ) (σ : Equiv.Perm (Fin m × Fin n)) :
    σ ∈ (permWreathToPerm m n).range ↔
      ∀ (i : Fin m) (j j' : Fin n), (σ (i, j)).1 = (σ (i, j')).1 := by
  rw [permWreathToPerm, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
  constructor
  · rintro ⟨τ, hτ⟩ i j j'
    rw [hτ (i, j), hτ (i, j')]
  · intro h
    by_cases hn : n = 0
    · subst hn
      exact ⟨1, fun x ↦ Fin.elim0 x.2⟩
    · let j₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let f : Fin m → Fin m := fun i ↦ (σ (i, j₀)).1
      have hsurj : Function.Surjective f := fun k ↦ by
        obtain ⟨⟨i, j⟩, hij⟩ := σ.surjective (k, j₀)
        exact ⟨i, by dsimp [f]; rw [h i j₀ j, hij]⟩
      have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      exact ⟨Equiv.ofBijective f hbij, fun ⟨i, j⟩ ↦ h i j j₀⟩

/-- The projection $p_1 : S_m \wr S_n \to S_m$ onto the top permutation group. -/
def wreathTopProj (m n : ℕ) : PermWreath m n →* Equiv.Perm (Fin m) :=
  SemidirectProduct.rightHom

/-- Evaluation of the top projection `wreathTopProj`. -/
@[simp, grind =]
theorem wreathTopProj_apply (m n : ℕ) (w : PermWreath m n) :
    wreathTopProj m n w = w.right :=
  rfl

/-- The coordinate map $\pi_i : S_m \wr S_n \to S_n$ extracting the $i$-th base permutation. -/
def wreathCoordProj (m n : ℕ) (i : Fin m) (w : PermWreath m n) : Equiv.Perm (Fin n) :=
  w.left i

/-- Definitional unfolding of `wreathCoordProj`. -/
@[simp, grind =]
theorem wreathCoordProj_def (m n : ℕ) (i : Fin m) (w : PermWreath m n) :
    wreathCoordProj m n i w = w.left i :=
  rfl

/-- Restriction of the $i$-th coordinate projection $\pi_i$ to $\ker(p_1)$, where it forms a
group homomorphism into $S_n$. -/
def wreathKerCoordHom (m n : ℕ) (i : Fin m) :
    (wreathTopProj m n).ker →* Equiv.Perm (Fin n) where
  toFun w := (w : PermWreath m n).left i
  map_one' := rfl
  map_mul' a b := by
    have ha : (a : PermWreath m n).right = 1 := a.2
    rw [Subgroup.coe_mul, TauCeti.PermutationWreathProduct.mul_left, ha, inv_one, one_smul]

/-- Evaluation of `wreathKerCoordHom` on an element of $\ker(p_1)$. -/
@[simp, grind =]
theorem wreathKerCoordHom_apply (m n : ℕ) (i : Fin m) (w : (wreathTopProj m n).ker) :
    wreathKerCoordHom m n i w = (w : PermWreath m n).left i :=
  rfl

/-- For a subgroup $H \le S_m \wr S_n$, the image $\pi_i(H \cap \ker(p_1)) \le S_n$ on the
$i$-th block. -/
def wreathBlockImage (m n : ℕ) (i : Fin m) (H : Subgroup (PermWreath m n)) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (H.subgroupOf (wreathTopProj m n).ker).map (wreathKerCoordHom m n i)

/-- Membership criterion for `wreathBlockImage`. -/
@[simp, grind =]
theorem mem_wreathBlockImage_iff (m n : ℕ) (i : Fin m) (H : Subgroup (PermWreath m n))
    (τ : Equiv.Perm (Fin n)) :
    τ ∈ wreathBlockImage m n i H ↔
      ∃ w : PermWreath m n, w ∈ H ∧ w.right = 1 ∧ w.left i = τ := by
  simp only [wreathBlockImage, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    wreathKerCoordHom_apply]
  exact ⟨fun ⟨⟨w, hwker⟩, hwH, hwi⟩ ↦ ⟨w, hwH, hwker, hwi⟩,
    fun ⟨w, hwH, hwker, hwi⟩ ↦ ⟨⟨w, hwker⟩, hwH, hwi⟩⟩

/-! ### Wreath Product Embedding of Transitive Groups with Normal Subgroups -/

/-- Every orbit of a normal non-transitive subgroup `N₂` of a transitive subgroup
`G ≤ Equiv.Perm (Fin (p * q))` with `|N₁| = |N₂|` for a transitive normal subgroup `N₁` has
cardinality `q` when `p < q` are primes. -/
private theorem card_orbit_eq_of_normal_nonTransitive
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (G : Subgroup (Equiv.Perm (Fin (p * q))))
    (hG : MulAction.IsPretransitive G (Fin (p * q)))
    (N₁ N₂ : Subgroup G) [N₂.Normal]
    (hN₁ : MulAction.IsPretransitive N₁ (Fin (p * q)))
    (hN₂ : ¬ MulAction.IsPretransitive N₂ (Fin (p * q)))
    (hcard : Nat.card N₁ = Nat.card N₂) (a₀ : Fin (p * q)) :
    Nat.card (MulAction.orbit N₂ a₀) = q := by
  classical
  set B : Set (Fin (p * q)) := MulAction.orbit N₂ a₀
  set k : ℕ := Nat.card B
  have horb : ∀ x : Fin (p * q), Nat.card (MulAction.orbit N₂ x) = k :=
    fun x ↦ (card_orbit_eq_of_normal_of_isPretransitive G hG N₂ a₀ x).symm
  have hkdvd : k ∣ p * q := by
    let s := MulAction.orbitRel N₂ (Fin (p * q))
    have hfib : ∀ c : Quotient s,
        Nat.card {x : Fin (p * q) // Quotient.mk s x = c} = k := by
      intro c
      obtain ⟨x₀, rfl⟩ := Quotient.exists_rep c
      have heq : {x : Fin (p * q) // Quotient.mk s x = ⟦x₀⟧} ≃ MulAction.orbit N₂ x₀ :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, MulAction.orbitRel_apply.mp (Quotient.eq.mp hx)⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, Quotient.sound (MulAction.orbitRel_apply.mpr hx)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr heq, horb x₀]
    have hcard_pq : Nat.card (Fin (p * q)) = Nat.card (Quotient s) * k := by
      rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm]
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib' : ∀ c : Quotient s,
          Fintype.card {x : Fin (p * q) // Quotient.mk s x = c} = k := fun c ↦ by
        simpa [Nat.card_eq_fintype_card] using hfib c
      simp_rw [hfib']
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_fin] at hcard_pq
    exact ⟨Nat.card (Quotient s), hcard_pq.trans (mul_comm _ _)⟩
  have hkne : k ≠ p * q := by
    intro hk
    have hcomp : Fintype.card {x : Fin (p * q) // x ∉ B} = 0 := by
      have hsum := Fintype.card_subtype_compl (p := fun x : Fin (p * q) ↦ x ∈ B)
      have hB' : Fintype.card B = p * q := by
        simpa [k, Nat.card_eq_fintype_card] using hk
      rw [hB', Fintype.card_fin] at hsum
      omega
    have hempty : IsEmpty {x : Fin (p * q) // x ∉ B} := Fintype.card_eq_zero_iff.mp hcomp
    have hB_univ : B = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx
      exact hempty.false ⟨x, hx⟩
    exact hN₂ ((MulAction.isPretransitive_iff_orbit_eq_univ a₀).mpr hB_univ)
  have hqN₁ : q ∣ Nat.card N₁ := by
    have horb₁ : Fin (p * q) ≃ N₁ ⧸ MulAction.stabilizer N₁ a₀ :=
      (Equiv.Set.univ (Fin (p * q))).symm.trans
        ((Equiv.subtypeEquivRight fun x ↦ by simp [MulAction.orbit_eq_univ]).trans
          (MulAction.orbitEquivQuotientStabilizer N₁ a₀))
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer N₁ a₀)
    rw [← Nat.card_congr horb₁, Nat.card_fin] at hlag
    exact (dvd_mul_left q p).trans (dvd_mul_of_dvd_left dvd_rfl _ |>.trans (dvd_of_eq hlag.symm))
  have hN₂_dvd : Nat.card N₂ ∣ (Nat.factorial k) ^ (p * q) := by
    let φ : N₂ →* ∀ x : Fin (p * q), Equiv.Perm (MulAction.orbit N₂ x) :=
      { toFun := fun g x ↦ MulAction.toPerm g
        map_one' := by ext x ⟨y, hy⟩; simp
        map_mul' := fun a b ↦ by ext x ⟨y, hy⟩; simp [mul_smul] }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
      exact congrArg (fun f ↦ (f x ⟨x, MulAction.mem_orbit_self x⟩).1) hab
    have hpi : Nat.card (∀ x : Fin (p * q), Equiv.Perm (MulAction.orbit N₂ x)) =
        (Nat.factorial k) ^ (p * q) := by
      rw [Nat.card_pi]
      simp_rw [Nat.card_perm, horb]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hpi ▸ Subgroup.card_dvd_of_injective φ hφ_inj
  have hnot_dvd_fact : ∀ m : ℕ, m < q → ¬ (q ∣ Nat.factorial m) := by
    intro m hm hdiv
    induction m with
    | zero => exact hq.ne_one (Nat.eq_one_of_dvd_one hdiv)
    | succ m ih =>
      rw [Nat.factorial_succ] at hdiv
      rcases hq.dvd_mul.mp hdiv with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (by omega)
      · exact ih (by omega) h2
  obtain ⟨k₁, k₂, hk₁, hk₂, hk_eq⟩ := Nat.dvd_mul.mp hkdvd
  rw [← hk_eq] at hkne hN₂_dvd ⊢
  rcases hp.eq_one_or_self_of_dvd k₁ hk₁ with rfl | hk₁_p <;>
    rcases hq.eq_one_or_self_of_dvd k₂ hk₂ with rfl | hk₂_q
  · exfalso
    have hqdvd : q ∣ (Nat.factorial 1) ^ (p * q) := (hcard ▸ hqN₁).trans hN₂_dvd
    exact hnot_dvd_fact 1 hq.one_lt (Nat.Prime.dvd_of_dvd_pow hq hqdvd)
  · simp [hk₂_q]
  · exfalso
    rw [hk₁_p, mul_one] at hN₂_dvd
    exact hnot_dvd_fact p hpq (Nat.Prime.dvd_of_dvd_pow hq ((hcard ▸ hqN₁).trans hN₂_dvd))
  · exact absurd (by rw [hk₁_p, hk₂_q]) hkne

/-- For primes `p < q`, any transitive subgroup `G ≤ Equiv.Perm (Fin (p * q))` containing a
transitive subgroup `N₁` and a non-transitive normal subgroup `N₂` of equal cardinality embeds
into `PermWreath p q` such that `N₁` acts transitively on `Fin p × Fin q`, `N₂` maps into
`ker(wreathTopProj p q)`, and each `wreathBlockImage p q i (Subgroup.map θ N₂)` acts
transitively on `Fin q`. -/
theorem exists_wreath_embedding_of_normal_nonTransitive
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (G : Subgroup (Equiv.Perm (Fin (p * q))))
    (hG : MulAction.IsPretransitive G (Fin (p * q)))
    (N₁ N₂ : Subgroup G) [N₂.Normal]
    (hN₁ : MulAction.IsPretransitive N₁ (Fin (p * q)))
    (hN₂ : ¬ MulAction.IsPretransitive N₂ (Fin (p * q)))
    (hcard : Nat.card N₁ = Nat.card N₂) :
    ∃ θ : G →* PermWreath p q,
      Function.Injective θ ∧
      MulAction.IsPretransitive (Subgroup.map θ N₁) (Fin p × Fin q) ∧
      Subgroup.map θ N₂ ≤ (wreathTopProj p q).ker ∧
      ∀ i : Fin p,
        MulAction.IsPretransitive (wreathBlockImage p q i (Subgroup.map θ N₂)) (Fin q) := by
  let a₀ : Fin (p * q) := ⟨0, Nat.mul_pos hp.pos hq.pos⟩
  let B : Set (Fin (p * q)) := MulAction.orbit N₂ a₀
  have hBne : B.Nonempty := ⟨a₀, MulAction.mem_orbit_self a₀⟩
  have hB : MulAction.IsBlock G B := by
    intro g₁ g₂ hne
    have hg₁ : g₁ • B = MulAction.orbit N₂ (g₁ • a₀) := smul_orbit_eq_orbit_smul G N₂ g₁ a₀
    have hg₂ : g₂ • B = MulAction.orbit N₂ (g₂ • a₀) := smul_orbit_eq_orbit_smul G N₂ g₂ a₀
    rw [hg₁, hg₂] at hne ⊢
    by_contra hnot
    obtain ⟨x, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp hnot
    exact hne ((MulAction.orbit_eq_iff.mpr hx₁).symm.trans (MulAction.orbit_eq_iff.mpr hx₂))
  have hcardB : Nat.card B = q :=
    card_orbit_eq_of_normal_nonTransitive hp hq hpq G hG N₁ N₂ hN₁ hN₂ hcard a₀
  have hcardOrb : Nat.card (MulAction.orbit G B) = p := by
    have hprod : Nat.card (Fin (p * q)) = Nat.card (MulAction.orbit G B) * q := by
      rw [Nat.card_congr (hB.imprimitivityEquiv hBne), Nat.card_prod, hcardB]
    rw [Nat.card_fin] at hprod
    exact (Nat.mul_right_cancel hq.pos hprod).symm
  let eB : B ≃ Fin q := Finite.equivFinOfCardEq hcardB
  let eOrb : MulAction.orbit G B ≃ Fin p := Finite.equivFinOfCardEq hcardOrb
  let Φ : G →* TauCeti.WreathProduct (Equiv.Perm B) (MulAction.orbit G B) :=
    hB.toWreathProduct hBne
  let Ψ₁ : TauCeti.WreathProduct (Equiv.Perm B) (MulAction.orbit G B) →*
      TauCeti.WreathProduct (Equiv.Perm (Fin q)) (MulAction.orbit G B) :=
    TauCeti.WreathProduct.map eB.permCongrHom.toMonoidHom
  let Ψ₂ : TauCeti.WreathProduct (Equiv.Perm (Fin q)) (MulAction.orbit G B) ≃* PermWreath p q :=
    TauCeti.WreathProduct.congr eOrb
  let θ : G →* PermWreath p q := Ψ₂.toMonoidHom.comp (Ψ₁.comp Φ)
  let E : Fin (p * q) ≃ Fin p × Fin q :=
    (hB.imprimitivityEquiv hBne).trans (Equiv.prodCongr eOrb eB)
  have hE_smul : ∀ (g : G) (x : Fin (p * q)), E (g • x) = θ g • E x := by
    intro g x
    simp only [E, Equiv.trans_apply, hB.imprimitivityEquiv_smul hBne g x]
    ext
    · simp [θ, Ψ₂, Ψ₁, Φ, TauCeti.WreathProduct.imprimitive_smul]
    · simp [θ, Ψ₂, Ψ₁, Φ, TauCeti.WreathProduct.imprimitive_smul]
  have hθ_inj : Function.Injective θ := by
    have hΦ_inj : Function.Injective Φ := by
      rw [MulAction.IsBlock.toWreathProduct_injective_iff]
      exact ⟨fun h ↦ Subtype.ext (Equiv.ext h)⟩
    have hΨ₁_inj : Function.Injective Ψ₁ := by
      have hcomp : (TauCeti.WreathProduct.map eB.permCongrHom.symm.toMonoidHom).comp Ψ₁ =
          MonoidHom.id _ := by
        rw [← TauCeti.WreathProduct.map_comp]
        convert TauCeti.WreathProduct.map_id
        ext
        simp
      exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)
    exact Ψ₂.injective.comp (hΨ₁_inj.comp hΦ_inj)
  have hθN₂_ker : Subgroup.map θ N₂ ≤ (wreathTopProj p q).ker := by
    rintro _ ⟨n₂, hn₂, rfl⟩
    rw [MonoidHom.mem_ker, wreathTopProj_apply]
    have hΦ_right : (Φ n₂).right = 1 := by
      rw [MulAction.IsBlock.toWreathProduct_right]
      refine Equiv.ext fun C ↦ ?_
      obtain ⟨g, hgC⟩ := C.2
      apply Subtype.ext
      change n₂ • (C : Set (Fin (p * q))) = C
      rw [← hgC]
      change n₂ • (g • B) = g • B
      have hgB : g • B = MulAction.orbit N₂ (g • a₀) := smul_orbit_eq_orbit_smul G N₂ g a₀
      rw [hgB]
      exact MulAction.smul_orbit (⟨n₂, hn₂⟩ : N₂) (g • a₀)
    simp only [θ, Ψ₂, Ψ₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      TauCeti.WreathProduct.congr_right, TauCeti.WreathProduct.map_right, hΦ_right]
    ext i
    simp
  refine ⟨θ, hθ_inj, ?_, hθN₂_ker, ?_⟩
  · constructor
    intro y₁ y₂
    obtain ⟨n₁, hn₁⟩ := MulAction.exists_smul_eq N₁ (E.symm y₁) (E.symm y₂)
    have hmem : θ n₁ ∈ Subgroup.map θ N₁ := Subgroup.mem_map_of_mem θ n₁.2
    refine Exists.intro ⟨θ n₁, hmem⟩ ?_
    change θ n₁ • y₁ = y₂
    rw [← E.apply_symm_apply y₁, ← hE_smul n₁ (E.symm y₁)]
    exact (congrArg E hn₁).trans (E.apply_symm_apply y₂)
  · intro i
    constructor
    intro y₁ y₂
    let C : MulAction.orbit G B := eOrb.symm i
    let x₁ : Fin (p * q) := (hB.imprimitivityEquiv hBne).symm (C, eB.symm y₁)
    let x₂ : Fin (p * q) := (hB.imprimitivityEquiv hBne).symm (C, eB.symm y₂)
    have hx₁C : x₁ ∈ (C : Set (Fin (p * q))) :=
      (hB.imprimitivityEquiv_symm_apply_mem_iff hBne (C, eB.symm y₁)).mpr rfl
    have hx₂C : x₂ ∈ (C : Set (Fin (p * q))) :=
      (hB.imprimitivityEquiv_symm_apply_mem_iff hBne (C, eB.symm y₂)).mpr rfl
    obtain ⟨g, hgC⟩ := C.2
    have hC_orb : (C : Set (Fin (p * q))) = MulAction.orbit N₂ (g • a₀) := by
      rw [← hgC]
      exact smul_orbit_eq_orbit_smul G N₂ g a₀
    rw [hC_orb] at hx₁C hx₂C
    obtain ⟨k₁, hk₁⟩ := MulAction.mem_orbit_iff.mp hx₁C
    obtain ⟨k₂, hk₂⟩ := MulAction.mem_orbit_iff.mp hx₂C
    let n₂ : N₂ := k₂ * k₁⁻¹
    have hn₂ : n₂ • x₁ = x₂ := by
      dsimp [n₂]
      rw [← hk₁, ← mul_smul, inv_mul_cancel_right, hk₂]
    have hw_mem : θ n₂ ∈ Subgroup.map θ N₂ := Subgroup.mem_map_of_mem θ n₂.2
    have hw_ker : (θ n₂).right = 1 := by
      simpa [wreathTopProj_apply] using hθN₂_ker hw_mem
    refine ⟨⟨(θ n₂).left i, (mem_wreathBlockImage_iff p q i (Subgroup.map θ N₂) _).mpr
      ⟨θ n₂, hw_mem, hw_ker, rfl⟩⟩, ?_⟩
    have hEx₁ : E x₁ = (i, y₁) := by
      simp [E, x₁, C]
    have hEx₂ : E x₂ = (i, y₂) := by
      simp [E, x₂, C]
    have hact := hE_smul n₂ x₁
    change E (n₂ • x₁) = θ n₂ • E x₁ at hact
    rw [hn₂, hEx₂, hEx₁, TauCeti.WreathProduct.imprimitive_smul, hw_ker, Equiv.Perm.one_apply]
      at hact
    exact (congrArg Prod.snd hact).symm

/-- Helper for the non-normal counterexample: if every element of a subgroup of
`Equiv.Perm (Fin 3)` is either `1` or `a`, then it does not act transitively on `Fin 3`. -/
private theorem not_isPretransitive_of_subset_pair {H : Subgroup (Equiv.Perm (Fin 3))}
    (a : Equiv.Perm (Fin 3)) (hH : ∀ τ ∈ H, τ = 1 ∨ τ = a) :
    ¬ MulAction.IsPretransitive H (Fin 3) := by
  intro htrans
  obtain ⟨⟨τ₁, hτ₁⟩, h1⟩ := MulAction.exists_smul_eq H (0 : Fin 3) 1
  obtain ⟨⟨τ₂, hτ₂⟩, h2⟩ := MulAction.exists_smul_eq H (0 : Fin 3) 2
  have h1' : τ₁ 0 = 1 := h1
  have h2' : τ₂ 0 = 2 := h2
  have ha1 : a 0 = 1 := by
    rcases hH τ₁ hτ₁ with rfl | rfl
    · exact absurd h1' (by decide)
    · exact h1'
  have ha2 : a 0 = 2 := by
    rcases hH τ₂ hτ₂ with rfl | rfl
    · exact absurd h2' (by decide)
    · exact h2'
  exact absurd (ha1.symm.trans ha2) (by decide)

/-- Without the normality hypothesis on `N₂`, the wreath product embedding conclusion fails:
for `p = 2` and `q = 3`, there exist a transitive subgroup `G ≤ Equiv.Perm (Fin (2 * 3))`, a
normal transitive subgroup `N₁` of `G`, and a non-normal, non-transitive subgroup `N₂` of `G`
with `Nat.card N₁ = Nat.card N₂` for which no injective homomorphism `θ : G →* PermWreath 2 3`
maps `N₁` to a transitive subgroup of `PermWreath 2 3` on `Fin 2 × Fin 3` and `N₂` into
`ker(wreathTopProj 2 3)` with transitive block images on `Fin 3`. -/
theorem exists_wreath_embedding_counterexample_of_not_normal :
    ∃ (G : Subgroup (Equiv.Perm (Fin (2 * 3))))
      (N₁ N₂ : Subgroup G) (_ : N₁.Normal),
      MulAction.IsPretransitive G (Fin (2 * 3)) ∧
      MulAction.IsPretransitive N₁ (Fin (2 * 3)) ∧
      ¬ MulAction.IsPretransitive N₂ (Fin (2 * 3)) ∧
      Nat.card N₁ = Nat.card N₂ ∧
      ∀ θ : G →* PermWreath 2 3,
        Function.Injective θ →
        MulAction.IsPretransitive (Subgroup.map θ N₁) (Fin 2 × Fin 3) →
        Subgroup.map θ N₂ ≤ (wreathTopProj 2 3).ker →
        ¬ ∀ i : Fin 2,
          MulAction.IsPretransitive (wreathBlockImage 2 3 i (Subgroup.map θ N₂)) (Fin 3) := by
  let S3 := Equiv.Perm (Fin 3)
  let c3 : S3 := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let s12 : S3 := Equiv.swap 0 1
  have hc3_cube : c3 ^ 3 = 1 := by decide
  have hc3_ne : c3 ≠ 1 := by decide
  have hs12_conj : s12 * c3 * s12⁻¹ = c3⁻¹ := by decide
  have hs12_ne : s12 ≠ 1 := by decide
  have hcenter : ∀ a : S3, a * c3 = c3 * a → a * s12 = s12 * a → a = 1 := by decide
  have hs3_gen : ∀ u : S3, u = 1 ∨ u = c3 ∨ u = c3 * c3 ∨ u = s12 ∨
      u = s12 * c3 ∨ u = s12 * (c3 * c3) := by decide
  have hs3_comm3 : ∀ u v : S3, u ≠ 1 → u ^ 3 = 1 → v ≠ 1 → v ^ 3 = 1 →
      u * v = v * u → v = u ∨ v = u⁻¹ := by decide
  let act : S3 × S3 →* Equiv.Perm S3 :=
    { toFun := fun g ↦
        { toFun := fun x ↦ g.1 * x * g.2⁻¹
          invFun := fun x ↦ g.1⁻¹ * x * g.2
          left_inv := fun x ↦ by simp [mul_assoc]
          right_inv := fun x ↦ by simp [mul_assoc] }
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by ext x; simp [mul_assoc, mul_inv_rev] }
  have hact_inj : Function.Injective act := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    have h1 : b₁⁻¹ * a₁ = b₂⁻¹ * a₂ := by
      have hx := congrArg (fun σ : Equiv.Perm S3 ↦ σ 1) hab
      have hx' : a₁ * a₂⁻¹ = b₁ * b₂⁻¹ := by simpa [act] using hx
      calc b₁⁻¹ * a₁ = b₁⁻¹ * (a₁ * a₂⁻¹) * a₂ := by simp [mul_assoc]
        _ = b₁⁻¹ * (b₁ * b₂⁻¹) * a₂ := by rw [hx']
        _ = b₂⁻¹ * a₂ := by simp
    have hcomm : ∀ x : S3, (b₁⁻¹ * a₁) * x = x * (b₁⁻¹ * a₁) := by
      intro x
      have hx := congrArg (fun σ : Equiv.Perm S3 ↦ σ x) hab
      have hx' : a₁ * x * a₂⁻¹ = b₁ * x * b₂⁻¹ := by simpa [act] using hx
      calc (b₁⁻¹ * a₁) * x = b₁⁻¹ * (a₁ * x * a₂⁻¹) * a₂ := by simp [mul_assoc]
        _ = b₁⁻¹ * (b₁ * x * b₂⁻¹) * a₂ := by rw [hx']
        _ = x * (b₂⁻¹ * a₂) := by simp [mul_assoc]
        _ = x * (b₁⁻¹ * a₁) := by rw [h1]
    have ha : b₁⁻¹ * a₁ = 1 := hcenter (b₁⁻¹ * a₁) (hcomm c3) (hcomm s12)
    have hb : b₂⁻¹ * a₂ = 1 := h1.symm.trans ha
    exact Prod.ext (inv_mul_eq_one.mp ha).symm (inv_mul_eq_one.mp hb).symm
  have hcard_s3 : Nat.card S3 = 2 * 3 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  let e : S3 ≃ Fin (2 * 3) := Finite.equivFinOfCardEq hcard_s3
  let ι : S3 × S3 →* Equiv.Perm (Fin (2 * 3)) := e.permCongrHom.toMonoidHom.comp act
  have hι_inj : Function.Injective ι := e.permCongrHom.injective.comp hact_inj
  let G : Subgroup (Equiv.Perm (Fin (2 * 3))) := ι.range
  let inlHom : S3 →* S3 × S3 := MonoidHom.inl S3 S3
  let diagHom : S3 →* S3 × S3 := MonoidHom.prod (MonoidHom.id S3) (MonoidHom.id S3)
  let N₁ : Subgroup G := (ι.comp inlHom).range.subgroupOf G
  let N₂ : Subgroup G := (ι.comp diagHom).range.subgroupOf G
  have hN₁_norm : N₁.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rcases g with ⟨_, a, rfl⟩
    rcases n with ⟨_, hnh⟩
    rcases hn with ⟨u, hu⟩
    refine ⟨a.1 * u * a.1⁻¹, ?_⟩
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, MonoidHom.comp_apply,
      inlHom, MonoidHom.inl_apply]
    have hu' : ι (u, 1) = _ := hu
    dsimp at hu'
    rw [← hu', ← map_inv, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp [mul_assoc]
  have hG_trans : MulAction.IsPretransitive G (Fin (2 * 3)) := by
    refine ⟨fun x y ↦ ?_⟩
    refine ⟨⟨ι (e.symm y * (e.symm x)⁻¹, 1), ⟨_, rfl⟩⟩, ?_⟩
    change (e.permCongrHom (act (e.symm y * (e.symm x)⁻¹, 1))) x = y
    simp [act, mul_assoc]
  have hN₁_trans : MulAction.IsPretransitive N₁ (Fin (2 * 3)) := by
    refine ⟨fun x y ↦ ?_⟩
    refine ⟨⟨⟨ι (e.symm y * (e.symm x)⁻¹, 1), ⟨_, rfl⟩⟩, ⟨e.symm y * (e.symm x)⁻¹, rfl⟩⟩, ?_⟩
    change (e.permCongrHom (act (e.symm y * (e.symm x)⁻¹, 1))) x = y
    simp [act, mul_assoc]
  have hN₂_not_trans : ¬ MulAction.IsPretransitive N₂ (Fin (2 * 3)) := by
    intro htrans
    obtain ⟨⟨⟨g, ⟨a, b⟩, hab⟩, ⟨u, hu⟩⟩, hsmul⟩ := MulAction.exists_smul_eq N₂ (e 1) (e s12)
    have hu' : ι (u, u) = g := hu
    have h1 : (ι (u, u)) (e 1) = e s12 := by
      have h' : g (e 1) = e s12 := hsmul
      rw [← hu'] at h'
      exact h'
    have h2 : (ι (u, u)) (e 1) = e 1 := by
      simp [ι, act]
    exact hs12_ne (e.injective (h1.symm.trans h2))
  have hcard_eq : Nat.card N₁ = Nat.card N₂ := by
    let f₁ : S3 →* G := (ι.comp inlHom).codRestrict G fun u ↦ ⟨(u, 1), rfl⟩
    let f₂ : S3 →* G := (ι.comp diagHom).codRestrict G fun u ↦ ⟨(u, u), rfl⟩
    have hf₁_inj : Function.Injective f₁ :=
      fun u v h ↦ congrArg Prod.fst (hι_inj (congrArg Subtype.val h))
    have hf₂_inj : Function.Injective f₂ :=
      fun u v h ↦ congrArg Prod.fst (hι_inj (congrArg Subtype.val h))
    have h1 : Nat.card N₁ = Nat.card S3 := by
      have hr : f₁.range = N₁ := by
        ext ⟨x, hx⟩
        simp only [f₁, N₁, MonoidHom.mem_range, Subgroup.mem_subgroupOf, Subtype.ext_iff]
        rfl
      rw [← hr]
      exact (Nat.card_congr (MonoidHom.ofInjective hf₁_inj).toEquiv).symm
    have h2 : Nat.card N₂ = Nat.card S3 := by
      have hr : f₂.range = N₂ := by
        ext ⟨x, hx⟩
        simp only [f₂, N₂, MonoidHom.mem_range, Subgroup.mem_subgroupOf, Subtype.ext_iff]
        rfl
      rw [← hr]
      exact (Nat.card_congr (MonoidHom.ofInjective hf₂_inj).toEquiv).symm
    exact h1.trans h2.symm
  refine ⟨G, N₁, N₂, hN₁_norm, hG_trans, hN₁_trans, hN₂_not_trans, hcard_eq, ?_⟩
  intro θ hθ_inj hN₁_map hN₂_ker hblock
  let ψ : S3 × S3 →* PermWreath 2 3 := θ.comp (ι.codRestrict G fun g ↦ ⟨g, rfl⟩)
  have hψ_inj : Function.Injective ψ :=
    hθ_inj.comp fun a b h ↦ hι_inj (congrArg Subtype.val h)
  have hperm2_cube : ∀ σ : Equiv.Perm (Fin 2), σ ^ 3 = 1 → σ = 1 := by decide
  have hperm2_ne : ∀ σ : Equiv.Perm (Fin 2), σ ≠ 1 → σ⁻¹ 0 = 1 := by decide
  have hc3_right : (ψ (c3, 1)).right = 1 := by
    apply hperm2_cube
    rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, ← map_pow, Prod.pow_mk, hc3_cube,
      one_pow]
    change SemidirectProduct.rightHom (ψ 1) = 1
    rw [map_one, map_one]
  have hy3_right : (ψ (1, c3)).right = 1 := by
    apply hperm2_cube
    rw [← SemidirectProduct.rightHom_eq_right, ← map_pow, ← map_pow, Prod.pow_mk, hc3_cube,
      one_pow]
    change SemidirectProduct.rightHom (ψ 1) = 1
    rw [map_one, map_one]
  have hs12_right_ne : (ψ (s12, 1)).right ≠ 1 := by
    intro hs12_one
    have hN₁_right : ∀ u : S3, (ψ (u, 1)).right = 1 := by
      intro u
      rcases hs3_gen u with rfl | rfl | rfl | rfl | rfl | rfl
      · change (ψ 1).right = 1
        rw [map_one, SemidirectProduct.one_right]
      · exact hc3_right
      · have hmul : (c3 * c3, (1 : S3)) = (c3, 1) * (c3, 1) := by ext <;> simp
        rw [hmul, map_mul, SemidirectProduct.mul_right, hc3_right, mul_one]
      · exact hs12_one
      · have hmul : (s12 * c3, (1 : S3)) = (s12, 1) * (c3, 1) := by ext <;> simp
        rw [hmul, map_mul, SemidirectProduct.mul_right, hs12_one, hc3_right, mul_one]
      · have hmul : (s12 * (c3 * c3), (1 : S3)) = (s12, 1) * ((c3, 1) * (c3, 1)) := by
          ext <;> simp
        rw [hmul, map_mul, map_mul, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
          hs12_one, hc3_right, mul_one, mul_one]
    obtain ⟨⟨w, g, ⟨u, hu⟩, hgw⟩, hw⟩ :=
      MulAction.exists_smul_eq (Subgroup.map θ N₁) ((0 : Fin 2), (0 : Fin 3)) (1, 0)
    have hg : g = ⟨ι (u, 1), ⟨(u, 1), rfl⟩⟩ := Subtype.ext hu.symm
    have hw_eq : w = ψ (u, 1) := by rw [← hgw, hg]; rfl
    have hfst : w.right 0 = 1 := congrArg Prod.fst hw
    rw [hw_eq, hN₁_right u, Equiv.Perm.one_apply] at hfst
    exact absurd hfst (by decide)
  have hs12_inv0 : (ψ (s12, 1)).right⁻¹ 0 = 1 := hperm2_ne _ hs12_right_ne
  let w₀ := (ψ (c3, 1)).left 0
  let w₁ := (ψ (c3, 1)).left 1
  let h₀ := (ψ (s12, 1)).left 0
  have hrel1 : h₀ * w₁ = w₀⁻¹ * h₀ := by
    have hprod : (s12, (1 : S3)) * (c3, 1) = (c3⁻¹, 1) * (s12, 1) := by
      ext
      · simp [← hs12_conj, mul_assoc]
      · simp
    have hL := congrArg (fun v : PermWreath 2 3 ↦ v.left 0) (congrArg ψ hprod)
    rw [map_mul, map_mul, TauCeti.PermutationWreathProduct.mul_left,
      TauCeti.PermutationWreathProduct.mul_left] at hL
    have hc3_inv : ψ (c3⁻¹, (1 : S3)) = (ψ (c3, 1))⁻¹ := by
      rw [← map_inv]
      congr 1
    have hc3_inv_right : (ψ (c3, 1))⁻¹.right = 1 := by
      rw [← SemidirectProduct.rightHom_eq_right, map_inv, SemidirectProduct.rightHom_eq_right,
        hc3_right, inv_one]
    rw [hc3_inv, TauCeti.PermutationWreathProduct.inv_left, hc3_right, hc3_inv_right,
      inv_one, one_smul, Equiv.Perm.smul_def, hs12_inv0] at hL
    exact hL
  have hw₀_cube : w₀ ^ 3 = 1 := by
    have hpow : (ψ (c3, 1)) ^ 3 = 1 := by
      rw [← map_pow, Prod.pow_mk, hc3_cube, one_pow]
      exact map_one ψ
    have h3 : (ψ (c3, 1) * (ψ (c3, 1) * ψ (c3, 1))).left 0 = 1 := by
      rw [← pow_three, hpow]
      rfl
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
      hc3_right, inv_one, one_smul] at h3
    simpa [w₀, pow_three, mul_assoc] using h3
  have hw₀_ne : w₀ ≠ 1 := by
    intro hw₀_one
    have hw₁_one : w₁ = 1 := by
      rw [hw₀_one, inv_one, one_mul] at hrel1
      exact mul_left_cancel hrel1
    have hψ_one : ψ (c3, 1) = 1 := by
      apply SemidirectProduct.ext
      · funext i
        match i with
        | ⟨0, _⟩ => exact hw₀_one
        | ⟨1, _⟩ => exact hw₁_one
      · exact hc3_right
    exact hc3_ne (congrArg Prod.fst (hψ_inj (hψ_one.trans (map_one ψ).symm)))
  let y₀ := (ψ (1, c3)).left 0
  let y₁ := (ψ (1, c3)).left 1
  have hrel2 : h₀ * y₁ = y₀ * h₀ := by
    have hprod : (s12, (1 : S3)) * (1, c3) = (1, c3) * (s12, 1) := by ext <;> simp
    have hL := congrArg (fun v : PermWreath 2 3 ↦ v.left 0) (congrArg ψ hprod)
    rw [map_mul, map_mul, TauCeti.PermutationWreathProduct.mul_left,
      TauCeti.PermutationWreathProduct.mul_left, hy3_right, inv_one, one_smul,
      Equiv.Perm.smul_def, hs12_inv0] at hL
    exact hL
  have hcomm : w₀ * y₀ = y₀ * w₀ := by
    have hprod : (c3, (1 : S3)) * (1, c3) = (1, c3) * (c3, 1) := by ext <;> simp
    have hL := congrArg (fun v : PermWreath 2 3 ↦ v.left 0) (congrArg ψ hprod)
    rw [map_mul, map_mul, TauCeti.PermutationWreathProduct.mul_left,
      TauCeti.PermutationWreathProduct.mul_left, hc3_right, hy3_right, inv_one, one_smul] at hL
    exact hL
  have hy₀_cube : y₀ ^ 3 = 1 := by
    have hpow : (ψ (1, c3)) ^ 3 = 1 := by
      rw [← map_pow, Prod.pow_mk, hc3_cube, one_pow]
      exact map_one ψ
    have h3 : (ψ (1, c3) * (ψ (1, c3) * ψ (1, c3))).left 0 = 1 := by
      rw [← pow_three, hpow]
      rfl
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
      hy3_right, inv_one, one_smul] at h3
    simpa [y₀, pow_three, mul_assoc] using h3
  have hy₀_ne : y₀ ≠ 1 := by
    intro hy₀_one
    have hy₁_one : y₁ = 1 := by
      rw [hy₀_one, one_mul] at hrel2
      exact mul_left_cancel hrel2
    have hψ_one : ψ (1, c3) = 1 := by
      apply SemidirectProduct.ext
      · funext i
        match i with
        | ⟨0, _⟩ => exact hy₀_one
        | ⟨1, _⟩ => exact hy₁_one
      · exact hy3_right
    exact hc3_ne (congrArg Prod.snd (hψ_inj (hψ_one.trans (map_one ψ).symm)))
  have hN₂_right : ∀ u : S3, (ψ (u, u)).right = 1 := by
    intro u
    have hmem : ψ (u, u) ∈ Subgroup.map θ N₂ := ⟨⟨ι (u, u), ⟨(u, u), rfl⟩⟩, ⟨u, rfl⟩, rfl⟩
    simpa [wreathTopProj_apply] using hN₂_ker hmem
  have hdiag_mul : ∀ (u v : S3) (i : Fin 2),
      (ψ (u * v, u * v)).left i = (ψ (u, u)).left i * (ψ (v, v)).left i := by
    intro u v i
    have hprod : (u * v, u * v) = (u, u) * (v, v) := rfl
    rw [hprod, map_mul, TauCeti.PermutationWreathProduct.mul_left, hN₂_right u, inv_one,
      one_smul]
  rcases hs3_comm3 w₀ y₀ hw₀_ne hw₀_cube hy₀_ne hy₀_cube hcomm with hy₀_eq | hy₀_eq
  · have hcc_1 : (ψ (c3, c3)).left 1 = 1 := by
      have hprod : (c3, c3) = (c3, (1 : S3)) * (1, c3) := by ext <;> simp
      rw [hprod, map_mul, TauCeti.PermutationWreathProduct.mul_left, hc3_right, inv_one,
        one_smul]
      change w₁ * y₁ = 1
      have hw₁' : w₁ = h₀⁻¹ * w₀⁻¹ * h₀ := eq_inv_mul_of_mul_eq (by simpa [mul_assoc] using hrel1)
      have hy₁' : y₁ = h₀⁻¹ * w₀ * h₀ := by
        rw [hy₀_eq] at hrel2
        exact eq_inv_mul_of_mul_eq (by simpa [mul_assoc] using hrel2)
      rw [hw₁', hy₁']
      simp [mul_assoc]
    refine not_isPretransitive_of_subset_pair ((ψ (s12, s12)).left 1) (fun τ hτ ↦ ?_) (hblock 1)
    rw [mem_wreathBlockImage_iff] at hτ
    obtain ⟨w, ⟨⟨g, ⟨u, hu⟩, hgw⟩, -, rfl⟩⟩ := hτ
    have hg : g = ⟨ι (u, u), ⟨(u, u), rfl⟩⟩ := Subtype.ext hu.symm
    have hw_eq : w = ψ (u, u) := by rw [← hgw, hg]; rfl
    rw [hw_eq]
    rcases hs3_gen u with rfl | rfl | rfl | rfl | rfl | rfl
    · left; change (ψ 1).left 1 = 1; rw [map_one]; rfl
    · left; exact hcc_1
    · left; rw [hdiag_mul c3 c3 1, hcc_1, one_mul]
    · right; rfl
    · right; rw [hdiag_mul s12 c3 1, hcc_1, mul_one]
    · right; rw [hdiag_mul s12 (c3 * c3) 1, hdiag_mul c3 c3 1, hcc_1, one_mul, mul_one]
  · have hcc_0 : (ψ (c3, c3)).left 0 = 1 := by
      have hprod : (c3, c3) = (c3, (1 : S3)) * (1, c3) := by ext <;> simp
      rw [hprod, map_mul, TauCeti.PermutationWreathProduct.mul_left, hc3_right, inv_one,
        one_smul]
      change w₀ * y₀ = 1
      rw [hy₀_eq, mul_inv_cancel]
    refine not_isPretransitive_of_subset_pair ((ψ (s12, s12)).left 0) (fun τ hτ ↦ ?_) (hblock 0)
    rw [mem_wreathBlockImage_iff] at hτ
    obtain ⟨w, ⟨⟨g, ⟨u, hu⟩, hgw⟩, -, rfl⟩⟩ := hτ
    have hg : g = ⟨ι (u, u), ⟨(u, u), rfl⟩⟩ := Subtype.ext hu.symm
    have hw_eq : w = ψ (u, u) := by rw [← hgw, hg]; rfl
    rw [hw_eq]
    rcases hs3_gen u with rfl | rfl | rfl | rfl | rfl | rfl
    · left; change (ψ 1).left 0 = 1; rw [map_one]; rfl
    · left; exact hcc_0
    · left; rw [hdiag_mul c3 c3 0, hcc_0, one_mul]
    · right; rfl
    · right; rw [hdiag_mul s12 c3 0, hcc_0, mul_one]
    · right; rw [hdiag_mul s12 (c3 * c3) 0, hdiag_mul c3 c3 0, hcc_0, one_mul, mul_one]

end Papers.arxiv_2311_11497
