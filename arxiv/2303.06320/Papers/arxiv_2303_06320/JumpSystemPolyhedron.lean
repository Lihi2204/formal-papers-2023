module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.ChainMaximization
public import Papers.arxiv_2303_06320.ExchangeAxioms

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Polyhedral Convex-Hull Theorem for Jump Systems

Formalization of Proposition 2 (`\label{prop:jump system}`, forward direction) from Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Section 2):

1. **Integer bisubmodularity of `jumpSupportFun J`**: for every nonempty jump system `J ⊆ V → ℤ`,
   `isIntBisubmodular_jumpSupportFun_of_isJumpSystem` proves `IsIntBisubmodular (jumpSupportFun J)`
   from box slicing and simultaneous chain maximization on `vecSqcap x y ⪯ vecSqcup x y`.
2. **Convex-hull equality**: `convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem` proves
   `convexHull ℝ (Pi.intCastAddMonoidHom V '' J) = intBisubmodularPolyhedron (jumpSupportFun J)`
   via `geometric_hahn_banach_point_closed` and decreasing `|w|` sorting for finite `J`, then
   finite box truncation for general nonempty `J`.
3. **Witness**: `convexHull_pairZeroTwo_eq_intBisubmodularPolyhedron` on `pairZeroTwo = {0, 2}`.

## Main declarations

- `Papers.arxiv_2303_06320.isIntBisubmodular_jumpSupportFun_of_isJumpSystem`.
- `Papers.arxiv_2303_06320.convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem`.
- `Papers.arxiv_2303_06320.isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem`.
- `Papers.arxiv_2303_06320.convexHull_pairZeroTwo_eq_intBisubmodularPolyhedron`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 2 (`\label{prop:jump system}`, forward direction):
  `Papers.arxiv_2303_06320.isIntBisubmodular_jumpSupportFun_of_isJumpSystem`,
  `Papers.arxiv_2303_06320.convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem`,
  `Papers.arxiv_2303_06320.isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section JumpPolyhedron

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma finite_inter_box [Finite V] {l u : V → ℤ} (J : Set (V → ℤ)) :
    (J ∩ {x : V → ℤ | ∀ v, l v ≤ x v ∧ x v ≤ u v}).Finite :=
  (Set.Finite.pi fun v ↦ Set.finite_Icc (l v) (u v)).subset fun _ hx v _ ↦ hx.2 v

private lemma dotProduct_pair_le_of_jumpSystem {J : Set (V → ℤ)} (hJ : IsJumpSystem J)
    {p q : V → ℤ} (hp : p ∈ J) (hq : q ∈ J) (x y : V → SignType) :
    ∃ r ∈ J, p ⬝ᵥ signVecInt (vecSqcap x y) + q ⬝ᵥ signVecInt (vecSqcup x y) ≤
      r ⬝ᵥ signVecInt x + r ⬝ᵥ signVecInt y := by
  let l : V → ℤ := fun v ↦ min (p v) (q v)
  let u : V → ℤ := fun v ↦ max (p v) (q v)
  let J' : Set (V → ℤ) := J ∩ {z : V → ℤ | ∀ v, l v ≤ z v ∧ z v ≤ u v}
  have hJ' : IsJumpSystem J' := hJ.inter_box l u
  have hfin : J'.Finite := finite_inter_box J
  have hpJ' : p ∈ J' := ⟨hp, fun v ↦ ⟨min_le_left _ _, le_max_left _ _⟩⟩
  have hqJ' : q ∈ J' := ⟨hq, fun v ↦ ⟨min_le_right _ _, le_max_right _ _⟩⟩
  have hne : J'.Nonempty := ⟨p, hpJ'⟩
  let ch : Fin 2 → (V → SignType) := ![vecSqcap x y, vecSqcup x y]
  have hchain : ∀ {i j : Fin 2}, i ≤ j → SignVecLe (ch i) (ch j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact signVecLe_refl _
    · rw [signVecLe_iff_forall]
      intro v hv
      change signSqcap (x v) (y v) ≠ 0 at hv
      change signSqcap (x v) (y v) = signSqcup (x v) (y v)
      rw [signSqcap_def] at hv ⊢
      rw [signSqcup_def]
      cases hx : x v <;> cases hy : y v <;> simp_all
    · simp at hij
    · exact signVecLe_refl _
  obtain ⟨r, hrJ', hr_max⟩ :=
    exists_simultaneous_max_on_chain_of_isJumpSystem hJ' hfin hne 1 ch hchain
  refine ⟨r, hrJ'.1, ?_⟩
  have h0 : p ⬝ᵥ signVecInt (vecSqcap x y) ≤ r ⬝ᵥ signVecInt (vecSqcap x y) :=
    hr_max 0 p hpJ'
  have h1 : q ⬝ᵥ signVecInt (vecSqcup x y) ≤ r ⬝ᵥ signVecInt (vecSqcup x y) :=
    hr_max 1 q hqJ'
  have hmod : r ⬝ᵥ signVecInt (vecSqcap x y) + r ⬝ᵥ signVecInt (vecSqcup x y) =
      r ⬝ᵥ signVecInt x + r ⬝ᵥ signVecInt y := by
    rw [← dotProduct_add, signVecInt_vecSqcap_add_vecSqcup, dotProduct_add]
  omega

/-- For every nonempty jump system `J ⊆ V → ℤ`, its support function `jumpSupportFun J` is
integer bisubmodular. -/
theorem isIntBisubmodular_jumpSupportFun_of_isJumpSystem {J : Set (V → ℤ)}
    (hJ : IsJumpSystem J) (hne : J.Nonempty) :
    IsIntBisubmodular (jumpSupportFun J) := by
  classical
  refine ⟨jumpSupportFun_zero hne, fun x y ↦ ?_⟩
  cases hfx : jumpSupportFun J x with
  | top => simp
  | coe cx =>
    cases hfy : jumpSupportFun J y with
    | top => simp
    | coe cy =>
      have hbound_pair : ∀ p ∈ J, ∀ q ∈ J,
          p ⬝ᵥ signVecInt (vecSqcap x y) + q ⬝ᵥ signVecInt (vecSqcup x y) ≤ cx + cy := by
        intro p hp q hq
        obtain ⟨r, hrJ, hrle⟩ := dotProduct_pair_le_of_jumpSystem hJ hp hq x y
        have hrx := dotProduct_le_jumpSupportFun hrJ x
        have hry := dotProduct_le_jumpSupportFun hrJ y
        rw [hfx, WithTop.coe_le_coe] at hrx
        rw [hfy, WithTop.coe_le_coe] at hry
        omega
      obtain ⟨p₀, hp₀⟩ := id hne
      have hbdd_cap :
          BddAbove ({k : ℤ | ∃ p ∈ J, p ⬝ᵥ signVecInt (vecSqcap x y) = k} : Set ℤ) := by
        refine ⟨cx + cy - p₀ ⬝ᵥ signVecInt (vecSqcup x y), ?_⟩
        rintro k ⟨p, hp, rfl⟩
        have hle := hbound_pair p hp p₀ hp₀
        omega
      have hbdd_cup :
          BddAbove ({k : ℤ | ∃ q ∈ J, q ⬝ᵥ signVecInt (vecSqcup x y) = k} : Set ℤ) := by
        refine ⟨cx + cy - p₀ ⬝ᵥ signVecInt (vecSqcap x y), ?_⟩
        rintro k ⟨q, hq, rfl⟩
        have hle := hbound_pair p₀ hp₀ q hq
        omega
      have hne_cap : jumpSupportFun J (vecSqcap x y) ≠ ⊤ := by
        rw [jumpSupportFun_def]
        simp [hbdd_cap]
      have hne_cup : jumpSupportFun J (vecSqcup x y) ≠ ⊤ := by
        rw [jumpSupportFun_def]
        simp [hbdd_cup]
      obtain ⟨p, hp, hpeq⟩ := exists_dotProduct_eq_jumpSupportFun_of_ne_top hne hne_cap
      obtain ⟨q, hq, hqeq⟩ := exists_dotProduct_eq_jumpSupportFun_of_ne_top hne hne_cup
      rw [← hpeq, ← hqeq, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact hbound_pair p hp q hq

private lemma dotProduct_sortDesc_prefix_sum {n : ℕ} (w : Fin n → ℝ) (y : Fin n → ℝ) :
    let σ := Tuple.sortDesc (fun i ↦ |w i|)
    let pref : Fin n → Fin n → ℝ := fun k i ↦
      if σ.symm i ≤ k then (if 0 ≤ w i then 1 else -1) else 0
    w ⬝ᵥ y =
      ∑ k : Fin n,
        (|w (σ k)| - (if hk : (k : ℕ) + 1 < n then |w (σ ⟨k + 1, hk⟩)| else 0)) *
          (pref k ⬝ᵥ y) := by
  classical
  intro σ pref
  let δ : Fin n → ℝ := fun k ↦
    |w (σ k)| - (if hk : (k : ℕ) + 1 < n then |w (σ ⟨k + 1, hk⟩)| else 0)
  have htel : ∀ m : Fin n,
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k), δ k = |w (σ m)| := by
    intro m
    have hrec : ∀ d : ℕ, ∀ m : Fin n, m.1 + d + 1 = n →
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k), δ k = |w (σ m)| := by
      intro d
      induction d with
      | zero =>
        intro m hm
        have hfilt : Finset.univ.filter (fun k : Fin n ↦ m ≤ k) = {m} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hmk ↦ Fin.ext (by omega), fun h ↦ by subst h; exact le_rfl⟩
        rw [hfilt, Finset.sum_singleton]
        have hnot : ¬ (m : ℕ) + 1 < n := by omega
        simp [δ, hnot]
      | succ d ih =>
        intro m hm
        have hm_lt : (m : ℕ) + 1 < n := by omega
        let m' : Fin n := ⟨m.1 + 1, hm_lt⟩
        have hm_lt' : m < m' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        have hfilt : Finset.univ.filter (fun k : Fin n ↦ m ≤ k) =
            insert m (Finset.univ.filter (fun k : Fin n ↦ m' ≤ k)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun hmk ↦ ?_, ?_⟩
          · by_cases heq : k = m
            · exact Or.inl heq
            · exact Or.inr (Fin.mk_le_mk.mpr
                (Nat.succ_le_of_lt (Fin.mk_lt_mk.mp (lt_of_le_of_ne hmk (Ne.symm heq)))))
          · rintro (rfl | hk)
            · exact le_rfl
            · exact le_trans hm_lt'.le hk
        have hm_not : m ∉ Finset.univ.filter (fun k : Fin n ↦ m' ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          exact hm_lt'
        rw [hfilt, Finset.sum_insert hm_not, ih m' (by simp [m']; omega)]
        simp [δ, hm_lt, m']
    exact hrec (n - 1 - m.1) m (by omega)
  have hrhs :
      ∑ k : Fin n, δ k * (pref k ⬝ᵥ y) =
        ∑ i : Fin n, (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ.symm i ≤ k), δ k) *
          (if 0 ≤ w i then 1 else -1) * y i := by
    simp_rw [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ k : Fin n, δ k * (pref k i * y i)
        = ∑ k : Fin n, (if σ.symm i ≤ k then δ k * ((if 0 ≤ w i then 1 else -1) * y i) else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [pref]
            split_ifs <;> ring
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ.symm i ≤ k),
            δ k * ((if 0 ≤ w i then 1 else -1) * y i) := by rw [← Finset.sum_filter]
      _ = (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ.symm i ≤ k), δ k) *
            ((if 0 ≤ w i then 1 else -1) * y i) := by rw [Finset.sum_mul]
      _ = (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ σ.symm i ≤ k), δ k) *
            (if 0 ≤ w i then 1 else -1) * y i := by ring
  rw [hrhs]
  simp_rw [htel, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hwi
  · rw [abs_of_nonneg hwi, mul_one]
  · rw [abs_of_neg (lt_of_not_ge hwi)]; ring

private lemma convexHull_eq_intBisubmodularPolyhedron_of_finite {J : Set (V → ℤ)}
    (hJ : IsJumpSystem J) (hfin : J.Finite) (hne : J.Nonempty) :
    convexHull ℝ (Pi.intCastAddMonoidHom V '' J) =
      intBisubmodularPolyhedron (jumpSupportFun J) := by
  classical
  refine Set.Subset.antisymm
    (convexHull_min (image_subset_intBisubmodularPolyhedron_jumpSupportFun J)
      (convex_intBisubmodularPolyhedron (jumpSupportFun J))) ?_
  intro y hy
  by_contra hy_not
  have hcomp : IsCompact (convexHull ℝ (Pi.intCastAddMonoidHom V '' J)) :=
    (hfin.image (Pi.intCastAddMonoidHom V)).isCompact_convexHull ℝ
  obtain ⟨w_lin, u, hwu_y, hwu_conv⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hy_not
  let n : ℕ := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    obtain ⟨p₀, hp₀⟩ := hne
    have hy_eq : y = Pi.intCastAddMonoidHom V p₀ := funext fun v ↦ isEmptyElim v
    exact hy_not (hy_eq ▸ subset_convexHull ℝ _ ⟨p₀, hp₀, rfl⟩)
  · let e : Fin n ≃ V := (Fintype.equivFin V).symm
    let w' : (V → ℝ) →ₗ[ℝ] ℝ := -w_lin.toLinearMap
    let w : Fin n → ℝ := fun i ↦ w' (Pi.single (e i) 1)
    have hw'_eq : ∀ z : V → ℝ, w' z = w ⬝ᵥ (z ∘ e) := fun z ↦ by
      have hz : z = ∑ i : Fin n, (z (e i)) • Pi.single (e i) (1 : ℝ) := by
        ext v
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single (e.symm v)
          (fun j _ hne_j ↦ by
            have hne_ev : v ≠ e j := fun h ↦ hne_j (e.eq_symm_apply.mpr h.symm)
            simp [hne_ev])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      conv_lhs => rw [hz]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, w, Function.comp_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    let σ := Tuple.sortDesc (fun i ↦ |w i|)
    let m : ℕ := n - 1
    have hm : m + 1 = n := Nat.sub_add_cancel hn_pos
    let prefFin : Fin (m + 1) → (Fin n → SignType) := fun k i ↦
      if σ.symm i ≤ ⟨k.1, by omega⟩ then (if 0 ≤ w i then 1 else -1) else 0
    let x : Fin (m + 1) → (V → SignType) := fun k v ↦ prefFin k (e.symm v)
    have hchain : ∀ {a b : Fin (m + 1)}, a ≤ b → SignVecLe (x a) (x b) := by
      intro a b hab
      rw [signVecLe_iff_forall]
      intro v hv
      simp only [x, prefFin] at hv ⊢
      by_cases ha : σ.symm (e.symm v) ≤ ⟨a.1, by omega⟩
      · have hb : σ.symm (e.symm v) ≤ ⟨b.1, by omega⟩ :=
          le_trans ha (Fin.mk_le_mk.mpr hab)
        simp [ha, hb]
      · simp [ha] at hv
    obtain ⟨pStar, hpStar, hpStar_max⟩ :=
      exists_simultaneous_max_on_chain_of_isJumpSystem hJ hfin hne m x hchain
    let δ : Fin n → ℝ := fun k ↦
      |w (σ k)| - (if hk : (k : ℕ) + 1 < n then |w (σ ⟨k + 1, hk⟩)| else 0)
    have hδ_nonneg : ∀ k : Fin n, 0 ≤ δ k := fun k ↦ by
      dsimp only [δ]
      split_ifs with hk
      · have hle : (⟨k.1 + 1, hk⟩ : Fin n) ≥ k := Fin.mk_le_mk.mpr (Nat.le_succ _)
        have hanti := Tuple.antitone_sortDesc (fun i ↦ |w i|) hle
        exact sub_nonneg.mpr hanti
      · rw [sub_zero]; exact abs_nonneg _
    have hpref_sign : ∀ (k : Fin n) (z : V → ℝ),
        (fun i ↦ if σ.symm i ≤ k then (if 0 ≤ w i then (1 : ℝ) else -1) else 0) ⬝ᵥ (z ∘ e) =
          z ⬝ᵥ signVecReal (x ⟨k.1, by omega⟩) := by
      intro k z
      simp only [dotProduct, Function.comp_apply]
      rw [← Fintype.sum_equiv e
        (fun i ↦ (if σ.symm i ≤ k then (if 0 ≤ w i then (1 : ℝ) else -1) else 0) * z (e i))
        (fun v ↦ z v * signVecReal (x ⟨k.1, by omega⟩) v)]
      intro i
      simp only [x, prefFin, signVecReal_apply, Equiv.symm_apply_apply]
      split_ifs <;> simp [mul_comm]
    have h_val_eq : ∀ z : V → ℝ,
        w' z = ∑ k : Fin n, δ k * (z ⬝ᵥ signVecReal (x ⟨k.1, by omega⟩)) := fun z ↦ by
      rw [hw'_eq z, dotProduct_sortDesc_prefix_sum w (z ∘ e)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hpref_sign k z]
    have hpStar_mem_conv : Pi.intCastAddMonoidHom V pStar ∈
        convexHull ℝ (Pi.intCastAddMonoidHom V '' J) :=
      subset_convexHull ℝ _ ⟨pStar, hpStar, rfl⟩
    have hsep_p : w' (Pi.intCastAddMonoidHom V pStar) < w' y := by
      have hlt : w_lin y < w_lin (Pi.intCastAddMonoidHom V pStar) :=
        lt_trans hwu_y (hwu_conv _ hpStar_mem_conv)
      change -w_lin (Pi.intCastAddMonoidHom V pStar) < -w_lin y
      exact neg_lt_neg hlt
    have hle_sum : w' y ≤ w' (Pi.intCastAddMonoidHom V pStar) := by
      rw [h_val_eq, h_val_eq]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hδ_nonneg k)
      let xk := x ⟨k.1, by omega⟩
      have hfxk : ((pStar ⬝ᵥ signVecInt xk : ℤ) : WithTop ℤ) = jumpSupportFun J xk := by
        apply le_antisymm (dotProduct_le_jumpSupportFun hpStar xk)
        obtain ⟨r, hrJ, hreq⟩ := exists_dotProduct_eq_jumpSupportFun_of_ne_top hne
          (jumpSupportFun_ne_top_of_finite hfin xk)
        rw [← hreq, WithTop.coe_le_coe]
        exact hpStar_max ⟨k.1, by omega⟩ r hrJ
      have hyxk := hy xk
      rw [castIntBisubFun_apply, ← hfxk, WithTop.map_coe, WithTop.coe_le_coe] at hyxk
      have hpx_eq : Pi.intCastAddMonoidHom V pStar ⬝ᵥ signVecReal xk =
          ((pStar ⬝ᵥ signVecInt xk : ℤ) : ℝ) := by
        simp [dotProduct, signVecReal_apply, signVecInt_apply]
      change y ⬝ᵥ signVecReal xk ≤ ((pStar ⬝ᵥ signVecInt xk : ℤ) : ℝ) at hyxk
      linarith
    exact hsep_p.not_ge hle_sum

/-- Convex-hull characterization of jump systems: for any nonempty jump system `J ⊆ V → ℤ`, the
convex hull of `J` in `V → ℝ` equals the integral bisubmodular polyhedron
`intBisubmodularPolyhedron (jumpSupportFun J)`. -/
theorem convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem {J : Set (V → ℤ)}
    (hJ : IsJumpSystem J) (hne : J.Nonempty) :
    convexHull ℝ (Pi.intCastAddMonoidHom V '' J) =
      intBisubmodularPolyhedron (jumpSupportFun J) := by
  classical
  refine Set.Subset.antisymm
    (convexHull_min (image_subset_intBisubmodularPolyhedron_jumpSupportFun J)
      (convex_intBisubmodularPolyhedron (jumpSupportFun J))) ?_
  intro y hy
  have hex_wit : ∀ x : V → SignType, ∃ p ∈ J,
      y ⬝ᵥ signVecReal x ≤ ((p ⬝ᵥ signVecInt x : ℤ) : ℝ) := fun x ↦ by
    cases hfx : jumpSupportFun J x with
    | top =>
      obtain ⟨N, hN⟩ := exists_int_gt (y ⬝ᵥ signVecReal x)
      obtain ⟨p, hp, hple⟩ := exists_dotProduct_ge_of_jumpSupportFun_eq_top hfx N
      refine ⟨p, hp, hN.le.trans ?_⟩
      exact_mod_cast hple
    | coe c =>
      obtain ⟨p, hp, hpeq⟩ := exists_dotProduct_eq_jumpSupportFun_of_eq_coe hne hfx
      have hyx := hy x
      rw [castIntBisubFun_apply, hfx, WithTop.map_coe, WithTop.coe_le_coe, ← hpeq] at hyx
      exact ⟨p, hp, hyx⟩
  choose px hpx_J hpx_le using hex_wit
  let S : Finset (V → ℤ) := Finset.univ.image px
  let l : V → ℤ := fun v ↦ S.inf' (Finset.image_nonempty.mpr Finset.univ_nonempty) (fun p ↦ p v)
  let u : V → ℤ := fun v ↦ S.sup' (Finset.image_nonempty.mpr Finset.univ_nonempty) (fun p ↦ p v)
  let J' : Set (V → ℤ) := J ∩ {z : V → ℤ | ∀ v, l v ≤ z v ∧ z v ≤ u v}
  have hpx_in_J' : ∀ x : V → SignType, px x ∈ J' := fun x ↦ by
    refine ⟨hpx_J x, fun v ↦ ?_⟩
    have hxS : px x ∈ S := Finset.mem_image_of_mem px (Finset.mem_univ x)
    exact ⟨Finset.inf'_le (fun p : V → ℤ ↦ p v) hxS,
      Finset.le_sup' (fun p : V → ℤ ↦ p v) hxS⟩
  have hJ' : IsJumpSystem J' := hJ.inter_box l u
  have hfin' : J'.Finite := finite_inter_box J
  have hne' : J'.Nonempty := ⟨px 0, hpx_in_J' 0⟩
  have hy' : y ∈ intBisubmodularPolyhedron (jumpSupportFun J') := by
    intro x
    have hle_px := hpx_le x
    have hle_f := dotProduct_le_jumpSupportFun (hpx_in_J' x) x
    have hne_top : jumpSupportFun J' x ≠ ⊤ := jumpSupportFun_ne_top_of_finite hfin' x
    lift jumpSupportFun J' x to ℤ using hne_top with c hc
    rw [WithTop.coe_le_coe] at hle_f
    rw [castIntBisubFun_apply, ← hc, WithTop.map_coe, WithTop.coe_le_coe]
    have hreal : ((px x ⬝ᵥ signVecInt x : ℤ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle_f
    exact hle_px.trans hreal
  have hy_conv' : y ∈ convexHull ℝ (Pi.intCastAddMonoidHom V '' J') := by
    rw [convexHull_eq_intBisubmodularPolyhedron_of_finite hJ' hfin' hne']
    exact hy'
  exact convexHull_mono (Set.image_mono Set.inter_subset_left) hy_conv'

/-- The convex hull of any nonempty jump system `J ⊆ V → ℤ` is an integral bisubmodular
polyhedron. -/
theorem isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem {J : Set (V → ℤ)}
    (hJ : IsJumpSystem J) (hne : J.Nonempty) :
    IsIntegralBisubmodularPolyhedron (convexHull ℝ (Pi.intCastAddMonoidHom V '' J)) :=
  ⟨jumpSupportFun J, isIntBisubmodular_jumpSupportFun_of_isJumpSystem hJ hne,
    convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem hJ hne⟩

/-- Concrete witness on `Unit`: the convex hull of `pairZeroTwo = {0, 2}` equals
`intBisubmodularPolyhedron (jumpSupportFun pairZeroTwo)` and is an integral bisubmodular
polyhedron, while `pairZeroTwo` is not hole-free. -/
theorem convexHull_pairZeroTwo_eq_intBisubmodularPolyhedron :
    convexHull ℝ (Pi.intCastAddMonoidHom Unit '' pairZeroTwo) =
        intBisubmodularPolyhedron (jumpSupportFun pairZeroTwo) ∧
      IsIntegralBisubmodularPolyhedron
        (convexHull ℝ (Pi.intCastAddMonoidHom Unit '' pairZeroTwo)) ∧
      ¬ IsHoleFree pairZeroTwo :=
  ⟨convexHull_eq_intBisubmodularPolyhedron_of_isJumpSystem
      isJumpSystem_pairZeroTwo pairZeroTwo_nonempty,
    isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem
      isJumpSystem_pairZeroTwo pairZeroTwo_nonempty,
    not_isHoleFree_pairZeroTwo⟩

end JumpPolyhedron

end Papers.arxiv_2303_06320
