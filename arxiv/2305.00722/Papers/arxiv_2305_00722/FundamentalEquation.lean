module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2305_00722.AssociatedFans

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jordan's Fundamental Equation

Formalization of Proposition `\ref{jor}` and Eqs. `\eqref{fund}`, `\eqref{eq}`, and `\eqref{nn}`
in Section 3 (`\label{sec3}`, lines 335–412) of Emmanuel Breuillard's exposition of Jordan's
original proof of his theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$
(`arXiv:2305.00722`), proved under standard Lean axioms:

- **Orbit decomposition over non-scalar elements**: partitioning $G \setminus \Phi$ into elements
  associated with $\Phi$ (`card_S1_eq`), with intermediate $M$-fans (`card_S2_eq`), and with
  non-scalar maximal $M$-fans (`card_S3_eq`).
- **Jordan's fundamental equation** (`jordan_fundamental_equation`):
  $$\frac{1}{g} = \sum_{i=1}^{k_3} \frac{1}{q_i} - \frac{b}{a}$$
  together with explicit conjugacy-orbit maximal $M$-fan representatives $\mathcal{F}_i$, index
  divisibility $q_i \mid g$, $q_i \ge 2 \omega_i \ge 2$, term-count bound
  $k_1 + k_2 + k_3 \le 2 n! N_0$, and explicit factorial bounds on $a$ and $|b|$ in terms of $n$
  and $N_0$.
- **Normalizer saturation** (`normal_and_relIndex_le_of_q_eq_g`): when $q_i = g$ for a maximal
  $M$-fan representative $\mathcal{F}_i$, $G$ normalizes $\mathcal{F}_i$ and
  $[G : \mathcal{F}_i] \le n! N_0$.
-/

public section

namespace Papers.arxiv_2305_00722

open Matrix
open scoped BigOperators

section FundamentalEquation

private lemma finite_of_le {n : ℕ} {K : Type*} [Field K]
    {H G : Subgroup (GL (Fin n) K)} [Finite G] (hHG : H ≤ G) : Finite H :=
  Finite.of_injective (Subgroup.inclusion hHG) (Subgroup.inclusion_injective _)

private lemma setFinite_of_subset {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} [Finite G] {S : Set (GL (Fin n) K)}
    (hSG : S ⊆ (G : Set (GL (Fin n) K))) : S.Finite :=
  (Set.toFinite (G : Set (GL (Fin n) K))).subset hSG

private lemma one_le_card_subgroup {n : ℕ} {K : Type*} [Field K]
    (H : Subgroup (GL (Fin n) K)) [Finite H] : 1 ≤ Nat.card H :=
  Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨⟨1, H.one_mem⟩⟩, ‹Finite H›⟩)

private lemma one_le_relIndex {n : ℕ} {K : Type*} [Field K]
    (H L : Subgroup (GL (Fin n) K)) [Finite L] : 1 ≤ H.relIndex L :=
  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero
    (Nat.pos_iff_ne_zero.mp (one_le_card_subgroup L)) (Subgroup.relIndex_dvd_card H L))

private lemma card_sub_eq_of_le {n : ℕ} {K : Type*} [Field K]
    (H G : Subgroup (GL (Fin n) K)) (hHG : H ≤ G) :
    Nat.card (H.subgroupOf G) = Nat.card H :=
  Nat.card_congr (((H.subgroupOf G).equivMapOfInjective G.subtype G.subtype_injective).trans
    (MulEquiv.subgroupCongr (Subgroup.map_subgroupOf_eq_of_le hHG))).toEquiv

private lemma relIndex_mul_card_of_le {n : ℕ} {K : Type*} [Field K]
    {H L : Subgroup (GL (Fin n) K)} (hHL : H ≤ L) : H.relIndex L * Nat.card H = Nat.card L := by
  have h1 := Subgroup.relIndex_mul_card H L; rwa [inf_of_le_left hHL] at h1

private lemma relIndex_mul_relIndex_of_le {n : ℕ} {K : Type*} [Field K]
    {H M L : Subgroup (GL (Fin n) K)} [Finite L] (hHM : H ≤ M) (hML : M ≤ L) :
    H.relIndex M * M.relIndex L = H.relIndex L := by
  have := finite_of_le (hHM.trans hML)
  refine Nat.eq_of_mul_eq_mul_right (one_le_card_subgroup H) ?_
  calc (H.relIndex M * M.relIndex L) * Nat.card H
      = M.relIndex L * (H.relIndex M * Nat.card H) := by ring
    _ = Nat.card L := by rw [relIndex_mul_card_of_le hHM, relIndex_mul_card_of_le hML]
    _ = H.relIndex L * Nat.card H := (relIndex_mul_card_of_le (hHM.trans hML)).symm

private lemma natCard_le_of_le {n : ℕ} {K : Type*} [Field K]
    {H L : Subgroup (GL (Fin n) K)} [Finite L] (hHL : H ≤ L) : Nat.card H ≤ Nat.card L := by
  have := finite_of_le hHL
  exact (Nat.le_mul_of_pos_left _ (one_le_relIndex H L)).trans_eq (relIndex_mul_card_of_le hHL)

private lemma card_coset_image_eq {n : ℕ} {K : Type*} [Field K]
    {L C : Subgroup (GL (Fin n) K)} [Fintype C] (hLC : L ≤ C)
    (P : GL (Fin n) K → Prop) [DecidablePred P] [DecidableEq (C ⧸ L.subgroupOf C)]
    (hmul : ∀ x ∈ C, P x → ∀ y ∈ L, P (x * y)) :
    let T : Finset C := Finset.univ.filter (fun x : C ↦ P x.1)
    T.card = (T.image (QuotientGroup.mk : C → C ⧸ L.subgroupOf C)).card * Nat.card L := by
  intro T
  classical
  let L_sub : Subgroup C := L.subgroupOf C
  let _ : Fintype L_sub := Fintype.ofFinite L_sub
  let π : C → C ⧸ L_sub := QuotientGroup.mk
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := T.image π)
    (fun _ hx ↦ Finset.mem_image_of_mem π hx)]
  have hfib : ∀ q ∈ T.image π, (T.filter (fun x ↦ π x = q)).card = Nat.card L := by
    intro q hq; obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
    rw [← card_sub_eq_of_le L C hLC, Nat.card_eq_fintype_card]; symm
    refine Finset.card_bij (fun (y : L_sub) _ ↦ x₀ * y.1) ?_
      (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel h)) ?_
    · intro y _; refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul x₀.1 x₀.2 (Finset.mem_filter.mp hx₀).2 y.1.1 y.2⟩, QuotientGroup.eq.mpr ?_⟩
      have heq : (x₀ * y.1)⁻¹ * x₀ = y.1⁻¹ := by group
      rw [heq]; exact L_sub.inv_mem y.2
    · intro x hx; exact ⟨⟨x₀⁻¹ * x, QuotientGroup.eq.mp ((Finset.mem_filter.mp hx).2).symm⟩,
        Finset.mem_univ _, mul_inv_cancel_left x₀ x⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

private lemma fan_comm_val {n M : ℕ} {K : Type*} [Field K]
    {F : Subgroup (GL (Fin n) K)} (hMF : IsMFan M F)
    {x y : GL (Fin n) K} (hx : x ∈ F) (hy : y ∈ F) : x * y = y * x :=
  have := IsMFan.isMulCommutative hMF
  congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : F) ⟨y, hy⟩)

private lemma conj_mem_group_iff {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K} (hh : h ∈ G) (x : GL (Fin n) K) :
    h * x * h⁻¹ ∈ G ↔ x ∈ G := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ G.mul_mem (G.mul_mem hh hx) (G.inv_mem hh)⟩
  have h1 := G.mul_mem (G.mul_mem (G.inv_mem hh) hx) hh
  have heq : h⁻¹ * (h * x * h⁻¹) * h = x := by group
  rwa [heq] at h1

private lemma conjSubgroup_eq_self_of_mem {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K} (hh : h ∈ G) : conjSubgroup h G = G := by
  ext x; rw [mem_conjSubgroup_iff]; exact conj_mem_group_iff (G.inv_mem hh) x

private lemma conj_mem_scalarSubgroup_iff {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K} (hh : h ∈ G) (x : GL (Fin n) K) :
    h * x * h⁻¹ ∈ scalarSubgroup G ↔ x ∈ scalarSubgroup G := by
  have hsc : ∀ (u y : GL (Fin n) K),
      y ∈ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range →
      u * y * u⁻¹ ∈ (Matrix.GeneralLinearGroup.scalar (Fin n) : Kˣ →* GL (Fin n) K).range := by
    rintro u _ ⟨c, rfl⟩; have hc : u * Matrix.GeneralLinearGroup.scalar (Fin n) c =
        Matrix.GeneralLinearGroup.scalar (Fin n) c * u :=
      Units.ext (Matrix.scalar_commute c.1 (fun r' ↦ mul_comm c.1 r') u.1).eq.symm
    exact ⟨c, by rw [hc]; group⟩
  simp only [mem_scalarSubgroup_iff, conj_mem_group_iff hh]
  refine ⟨fun ⟨hr, hxG⟩ ↦ ⟨?_, hxG⟩, fun ⟨hr, hxG⟩ ↦ ⟨hsc h x hr, hxG⟩⟩
  have h1 := hsc h⁻¹ (h * x * h⁻¹) hr; have heq : h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x := by group
  rwa [heq] at h1

private lemma conjSubgroup_scalarSubgroup {n : ℕ} {K : Type*} [Field K]
    {G : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K} (hh : h ∈ G) :
    conjSubgroup h (scalarSubgroup G) = scalarSubgroup G := by
  ext x; rw [mem_conjSubgroup_iff]; exact conj_mem_scalarSubgroup_iff (G.inv_mem hh) x

private lemma sum_over_orbits {G α : Type*} [Group G] [Finite G] [Finite α] [MulAction G α]
    (S : Finset α) (hinv : ∀ (g : G) (x : α), x ∈ S → g • x ∈ S)
    (w : α → ℕ) (hw : ∀ (g : G) (x : α), w (g • x) = w x) :
    ∃ (k : ℕ) (rep : Fin k → α), (∀ i : Fin k, rep i ∈ S) ∧
      (∀ i : Fin k, Nat.card (MulAction.orbit G (rep i)) *
          Nat.card (MulAction.stabilizer G (rep i)) = Nat.card G) ∧
      ∑ x ∈ S, w x = ∑ i ∈ Finset.range k, (if hi : i < k then
          Nat.card (MulAction.orbit G (rep ⟨i, hi⟩)) * w (rep ⟨i, hi⟩) else 0) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype α := Fintype.ofFinite α
  let rel := MulAction.orbitRel G α; let 𝒪 : Finset (Quotient rel) := S.image (Quotient.mk rel)
  let e : Fin 𝒪.card ≃ 𝒪 := 𝒪.equivFin.symm
  let rep : Fin 𝒪.card → α := fun i ↦ Quotient.out (e i).1
  have horb_of_eq : ∀ (i : Fin 𝒪.card) (z : α),
      Quotient.mk rel z = (e i).1 → z ∈ MulAction.orbit G (rep i) := fun i z hz ↦
    MulAction.orbitRel_apply.mp (Quotient.exact (hz.trans (Quotient.out_eq (e i).1).symm))
  have hrep_mem : ∀ i : Fin 𝒪.card, rep i ∈ S := fun i ↦ by
    obtain ⟨y, hyS, hyq⟩ := Finset.mem_image.mp (e i).2; obtain ⟨g, hg⟩ := horb_of_eq i y hyq
    exact (show rep i = g⁻¹ • y by change (e i).1.out = g⁻¹ • y; rw [← hg, inv_smul_smul]) ▸
      hinv g⁻¹ y hyS
  refine ⟨𝒪.card, rep, hrep_mem, fun i ↦ ?_, ?_⟩
  · let _ : Fintype ↑(MulAction.orbit G (rep i)) := Fintype.ofFinite _
    let _ : Fintype ↑(MulAction.stabilizer G (rep i)) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card]
    exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (rep i)
  · rw [← Finset.sum_fiberwise_of_maps_to (t := 𝒪) (fun _ hx ↦ Finset.mem_image_of_mem _ hx) w,
      ← Finset.sum_coe_sort 𝒪, ← e.sum_comp, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
    · let _ : Fintype ↑(MulAction.orbit G (rep ⟨i, hi⟩)) := Fintype.ofFinite _
      have hconst : ∀ z ∈ S.filter (fun z ↦ Quotient.mk rel z = (e ⟨i, hi⟩).1),
          w z = w (rep ⟨i, hi⟩) := fun z hz ↦ by
        obtain ⟨g, hg⟩ := horb_of_eq ⟨i, hi⟩ z (Finset.mem_filter.mp hz).2
        rw [← (hg : g • rep ⟨i, hi⟩ = z), hw g _]
      have hfib : (S.filter (fun z ↦ Quotient.mk rel z = (e ⟨i, hi⟩).1)).card =
          Nat.card (MulAction.orbit G (rep ⟨i, hi⟩)) := by
        rw [Nat.card_eq_fintype_card]
        refine Finset.card_bij (fun z hz ↦ (⟨z, horb_of_eq ⟨i, hi⟩ z
            (Finset.mem_filter.mp hz).2⟩ : _))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
        rintro ⟨z, hz⟩ _; obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hz
        exact ⟨g • rep ⟨i, hi⟩, Finset.mem_filter.mpr ⟨hinv g _ (hrep_mem ⟨i, hi⟩),
          (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)).trans
            (Quotient.out_eq (e ⟨i, hi⟩).1)⟩, Subtype.ext hg⟩
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfib]
    · rfl

private lemma conjSubgroup_ne_scalarSubgroup_iff {n : ℕ} {K : Type*} [Field K]
    {G F : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K} (hh : h ∈ G) :
    conjSubgroup h F ≠ scalarSubgroup G ↔ F ≠ scalarSubgroup G :=
  ⟨fun hne hF ↦ hne (hF.symm ▸ conjSubgroup_scalarSubgroup hh), fun hne hconj ↦ hne (by
    calc F = conjSubgroup h⁻¹ (conjSubgroup h F) := (conjSubgroup_inv_conjSubgroup h F).symm
      _ = scalarSubgroup G := by rw [hconj, conjSubgroup_scalarSubgroup (G.inv_mem hh)])⟩

private lemma conjSubgroup_isMaximalMFan_iff {n M : ℕ} {K : Type*} [Field K]
    {G F : Subgroup (GL (Fin n) K)} (hFG : F ≤ G) {h : GL (Fin n) K} (hh : h ∈ G) :
    IsMaximalMFan M G (conjSubgroup h F) ↔ IsMaximalMFan M G F := by
  have hG_conj := conjSubgroup_eq_self_of_mem hh
  have hG_inv := conjSubgroup_eq_self_of_mem (G.inv_mem hh)
  refine ⟨fun hmax ↦ ⟨hFG, by simpa [conjSubgroup_inv_conjSubgroup] using hmax.2.1.conj h⁻¹,
      fun F' hF'G hMF' hle ↦ ?_⟩,
    fun hmax ↦ ⟨by rw [← hG_conj]; exact conjSubgroup_mono h hFG, hmax.2.1.conj h,
      fun F' hF'G hMF' hle ↦ ?_⟩⟩
  · have h1 := hmax.2.2 (conjSubgroup h F') (by rw [← hG_conj]; exact conjSubgroup_mono h hF'G)
      (hMF'.conj h) (conjSubgroup_mono h hle)
    rw [← conjSubgroup_inv_conjSubgroup h F, h1, conjSubgroup_inv_conjSubgroup]
  · have h1 := hmax.2.2 (conjSubgroup h⁻¹ F') (by rw [← hG_inv]; exact conjSubgroup_mono h⁻¹ hF'G)
      (hMF'.conj h⁻¹) (by rw [← conjSubgroup_inv_conjSubgroup h F]; exact conjSubgroup_mono h⁻¹ hle)
    rw [h1, conjSubgroup_conjSubgroup_inv]

private lemma card_S1_eq.{u} {n M : ℕ} {K : Type u} [Field K]
    (hn : 2 ≤ n) (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M) (S_1 : Finset (GL (Fin n) K))
    (hS1_iff : ∀ x : GL (Fin n) K,
      x ∈ S_1 ↔ x ∈ G ∧ x ∉ scalarSubgroup G ∧ associatedFan M G x = scalarSubgroup G) :
    let N₀ := jordanStepFanIndex N_prev n M
    ∃ (k₁ : ℕ) (lam : ℕ → ℕ), (∀ i < k₁, 1 ≤ lam i ∧ lam i ≤ n * N₀) ∧
      (S_1.card : ℚ) = (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) := by
  classical
  intro N₀; let Φ := scalarSubgroup G; let _ : Fintype G := Fintype.ofFinite G
  have hΦ_le_G : Φ ≤ G := inf_le_right; have hΦ_fin : Finite Φ := finite_of_le hΦ_le_G
  let Φ_sub : Subgroup G := Φ.subgroupOf G; have hΦ_sub_norm : Φ_sub.Normal :=
    { conj_mem := fun x hx y ↦ by
        have hc := Subgroup.mem_center_iff.mp (scalarSubgroup_le_center_subgroup G hx) y
        simpa [hc, mul_assoc] using hx }
  let Q := G ⧸ Φ_sub; let _ : DecidableEq Q := Classical.decEq Q
  let actQ : MulAction G Q :=
    { smul := fun h q ↦ Quotient.liftOn' q (fun x ↦ (QuotientGroup.mk (h * x * h⁻¹) : Q))
        (fun x₁ x₂ hrel ↦ by
          rw [QuotientGroup.leftRel_apply] at hrel; rw [QuotientGroup.eq]
          rw [show (h * x₁ * h⁻¹)⁻¹ * (h * x₂ * h⁻¹) = h * (x₁⁻¹ * x₂) * h⁻¹ by group]
          exact hΦ_sub_norm.conj_mem _ hrel h)
      one_smul := fun q ↦ Quotient.inductionOn' q fun x ↦ by
        change (QuotientGroup.mk (1 * x * 1⁻¹) : Q) = QuotientGroup.mk x; simp
      mul_smul := fun h₁ h₂ q ↦ Quotient.inductionOn' q fun x ↦ by
        change (QuotientGroup.mk ((h₁ * h₂) * x * (h₁ * h₂)⁻¹) : Q) =
          QuotientGroup.mk (h₁ * (h₂ * x * h₂⁻¹) * h₁⁻¹); congr 1; group }
  let X₁ : Finset Q := (Finset.univ.filter (fun x : G ↦ x.1 ∈ S_1)).image QuotientGroup.mk
  have hS1_cosets : S_1.card = X₁.card * Nat.card Φ := by
    have hS1_G : S_1.card = (Finset.univ.filter (fun x : G ↦ x.1 ∈ S_1)).card :=
      Finset.card_bij (fun x hx ↦ (⟨x, ((hS1_iff x).mp hx).1⟩ : G))
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2, rfl⟩)
    have hcos := card_coset_image_eq hΦ_le_G (fun x ↦ x ∈ S_1) fun x _ hx y hy ↦ by
      obtain ⟨hxG, hx_ns, hx_F⟩ := (hS1_iff x).mp hx
      have hxyG : x * y ∈ G := G.mul_mem hxG (hΦ_le_G hy)
      have hxy_ns : x * y ∉ scalarSubgroup G :=
        fun hm ↦ hx_ns (by have h := Φ.mul_mem hm (Φ.inv_mem hy); simpa [Φ] using h)
      refine (hS1_iff _).mpr ⟨hxyG, hxy_ns, ?_⟩
      have hcent : Subgroup.centralizer ({x * y} : Set (GL (Fin n) K)) =
          Subgroup.centralizer ({x} : Set (GL (Fin n) K)) := by
        ext z; simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
        have hyz := Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hy) z
        have hxyz : x * y * z = x * z * y := by rw [mul_assoc, ← hyz, ← mul_assoc]
        exact ⟨fun hz ↦ by rw [hxyz] at hz; calc x * z = (x * z * y) * y⁻¹ := by group
            _ = z * x := by rw [hz]; group,
          fun hz ↦ by rw [hxyz, hz]; group⟩
      obtain ⟨hmax_xy, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hxyG hxy_ns
      obtain ⟨_, huniq_x, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hxG hx_ns
      rw [hcent] at hmax_xy
      exact (huniq_x _ hmax_xy).trans hx_F
    dsimp only [X₁] at *; exact hS1_G.trans hcos
  have hX₁_inv : ∀ (h : G) (q : Q), q ∈ X₁ → actQ.smul h q ∈ X₁ := by
    intro h q hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hx_ns, hx_F⟩ := (hS1_iff x.1).mp (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨h * x * h⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [hS1_iff]
    refine ⟨(h * x * h⁻¹).2, fun hsc ↦ hx_ns ((conj_mem_scalarSubgroup_iff h.2 x.1).mp hsc), ?_⟩
    change associatedFan M G (h.1 * x.1 * h.1⁻¹) = Φ
    rw [associatedFan_conj M h.2 x.1, hx_F]; exact conjSubgroup_scalarSubgroup h.2
  obtain ⟨k₁, repQ, hrepQ_mem, hrepQ_orb, hX₁_sum⟩ :=
    @sum_over_orbits G Q _ _ _ actQ X₁ hX₁_inv (fun _ ↦ 1) (fun _ _ ↦ rfl)
  choose g₁_elem hg₁_mem hg₁_eq using fun i : Fin k₁ ↦ Finset.mem_image.mp (hrepQ_mem i)
  let lam : ℕ → ℕ := fun i ↦
    if hi : i < k₁ then Φ.relIndex (cosetStabilizer G (g₁_elem ⟨i, hi⟩).1) else 1
  refine ⟨k₁, lam, fun i hi ↦ ?_, ?_⟩
  · simp only [lam, hi, ↓reduceDIte]; let gi := g₁_elem ⟨i, hi⟩
    obtain ⟨_, hgi_ns, hgi_F⟩ := (hS1_iff gi.1).mp (Finset.mem_filter.mp (hg₁_mem ⟨i, hi⟩)).2
    obtain ⟨hmax_gi, _, _, hΦ_le_F, hidx_cg⟩ :=
      centralizer_unique_maximal_mfan G hdiag hIH hM gi.2 hgi_ns
    rw [hgi_F] at hidx_cg; let Cg := G ⊓ Subgroup.centralizer ({gi.1} : Set (GL (Fin n) K))
    let Ng := cosetStabilizer G gi.1
    have hCg_le_Ng : Cg ≤ Ng := fun h ⟨hhG, hhc⟩ ↦ ⟨hhG, 1, Φ.one_mem,
      by rw [← Subgroup.mem_centralizer_iff.mp hhc gi.1 (Set.mem_singleton _)]; group⟩
    have hNg_fin : Finite Ng := finite_of_le (fun _ hh ↦ hh.1)
    have hinf_eq : Subgroup.centralizer ({gi.1} : Set (GL (Fin n) K)) ⊓ Ng = Cg := by
      ext h; simp only [Subgroup.mem_inf, Cg]
      exact ⟨fun ⟨hc, hN⟩ ↦ ⟨hN.1, hc⟩, fun ⟨hG, hc⟩ ↦ ⟨hc, hCg_le_Ng ⟨hG, hc⟩⟩⟩
    have hCg_Ng_idx : Cg.relIndex Ng ≤ n := by
      rw [← hinf_eq, Subgroup.inf_relIndex_right]
      exact centralizer_relIndex_cosetStabilizer_le (by omega) G gi.1
    change Φ.relIndex Cg ≤ N₀ at hidx_cg; refine ⟨one_le_relIndex Φ Ng, ?_⟩
    rw [← relIndex_mul_relIndex_of_le (hΦ_le_F.trans hmax_gi.1) hCg_le_Ng, mul_comm]
    exact Nat.mul_le_mul hCg_Ng_idx hidx_cg
  · have hX₁_card : (X₁.card : ℚ) = ∑ i ∈ Finset.range k₁, (if hi : i < k₁ then
          (Nat.card (@MulAction.orbit G Q actQ.toSMul (repQ ⟨i, hi⟩)) : ℚ) else 0) := by
      have h1 : (X₁.card : ℚ) = ((∑ x ∈ X₁, 1 : ℕ) : ℚ) := by simp
      rw [h1, hX₁_sum, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hS1_cosets, Nat.cast_mul, hX₁_card, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    have hi : i < k₁ := Finset.mem_range.mp hi_mem; simp only [hi, ↓reduceDIte, lam]
    let gi := g₁_elem ⟨i, hi⟩; let Ng := cosetStabilizer G gi.1
    have hNg_le_G : Ng ≤ G := fun _ hh ↦ hh.1; have hNg_fin : Finite Ng := finite_of_le hNg_le_G
    have hstab_eq : @MulAction.stabilizer G Q _ actQ (repQ ⟨i, hi⟩) = Ng.subgroupOf G := by
      rw [← hg₁_eq ⟨i, hi⟩]; ext h
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Ng, mem_cosetStabilizer_iff,
        h.2, true_and]
      change QuotientGroup.mk (h * gi * h⁻¹) = QuotientGroup.mk gi ↔ _; rw [QuotientGroup.eq]
      have hmem_iff : (h * gi * h⁻¹)⁻¹ * gi ∈ Φ_sub ↔ gi.1⁻¹ * (h.1 * gi.1 * h.1⁻¹) ∈ Φ := by
        change (h.1 * gi.1 * h.1⁻¹)⁻¹ * gi.1 ∈ Φ ↔ _
        rw [← Subgroup.inv_mem_iff,
          show ((h.1 * gi.1 * h.1⁻¹)⁻¹ * gi.1)⁻¹ = gi.1⁻¹ * (h.1 * gi.1 * h.1⁻¹) by group]
      rw [hmem_iff]; refine ⟨fun hm ↦ ⟨_, hm, by group⟩, by
        rintro ⟨φ, hφ, hconj⟩; rwa [show gi.1⁻¹ * (h.1 * gi.1 * h.1⁻¹) = φ by rw [hconj]; group]⟩
    have horb := hrepQ_orb ⟨i, hi⟩; rw [hstab_eq, card_sub_eq_of_le Ng G hNg_le_G] at horb
    have hΦ_le_Ng : Φ ≤ Ng := fun φ hφ ↦ ⟨hΦ_le_G hφ, 1, Φ.one_mem,
      by rw [← Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hφ) gi.1]; group⟩
    have hlam_pos : (0 : ℚ) < (Φ.relIndex Ng : ℚ) := Nat.cast_pos.mpr (one_le_relIndex Φ Ng)
    have hG_rat : (Nat.card (@MulAction.orbit G Q actQ.toSMul (repQ ⟨i, hi⟩)) : ℚ) *
        (Φ.relIndex Ng : ℚ) * (Nat.card Φ : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast (by rw [mul_assoc, relIndex_mul_card_of_le hΦ_le_Ng, horb] :
        Nat.card (@MulAction.orbit G Q actQ.toSMul (repQ ⟨i, hi⟩)) *
          Φ.relIndex Ng * Nat.card Φ = Nat.card G)
    calc (Nat.card (@MulAction.orbit G Q actQ.toSMul (repQ ⟨i, hi⟩)) : ℚ) * (Nat.card Φ : ℚ)
        = ((Nat.card (@MulAction.orbit G Q actQ.toSMul (repQ ⟨i, hi⟩)) : ℚ) *
            (Φ.relIndex Ng : ℚ) * (Nat.card Φ : ℚ)) * (1 / (Φ.relIndex Ng : ℚ)) := by
          field_simp [hlam_pos.ne']
      _ = (Nat.card G : ℚ) * (1 / (Φ.relIndex Ng : ℚ)) := by rw [hG_rat]

private lemma rat_orbit_mul_card {n : ℕ} {K : Type*} [Field K]
    {H NF G : Subgroup (GL (Fin n) K)} [Finite NF]
    (hH_le : H ≤ NF) (hdvd : Nat.card NF ∣ Nat.card G) :
    ((Nat.card G / Nat.card NF : ℕ) : ℚ) * (Nat.card H : ℚ) =
      (Nat.card G : ℚ) * (1 / (H.relIndex NF : ℚ)) := by
  have hpos : (0 : ℚ) < (H.relIndex NF : ℚ) := Nat.cast_pos.mpr (one_le_relIndex H NF)
  have h1 : ((Nat.card G / Nat.card NF : ℕ) : ℚ) * (Nat.card H : ℚ) * (H.relIndex NF : ℚ) =
      (Nat.card G : ℚ) := by
    exact_mod_cast (by
      calc (Nat.card G / Nat.card NF) * Nat.card H * H.relIndex NF
          = (Nat.card G / Nat.card NF) * (H.relIndex NF * Nat.card H) := by ring
        _ = Nat.card G := by rw [relIndex_mul_card_of_le hH_le, Nat.div_mul_cancel hdvd])
  field_simp [hpos.ne']; linarith

private lemma sum_over_fan_orbits.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M) (P : Subgroup (GL (Fin n) K) → Prop)
    (hP_conj : ∀ {h : GL (Fin n) K} {F : Subgroup (GL (Fin n) K)},
      h ∈ G → F ≤ G → (P (conjSubgroup h F) ↔ P F))
    (S : Finset (GL (Fin n) K))
    (hS_iff : ∀ x : GL (Fin n) K, x ∈ S ↔ x ∈ G ∧ x ∉ scalarSubgroup G ∧ P (associatedFan M G x)) :
    ∃ (k : ℕ) (rep : Fin k → Subgroup (GL (Fin n) K)),
      (∀ i : Fin k, rep i ≤ G ∧ P (rep i) ∧ ∃ x ∈ S, associatedFan M G x = rep i) ∧
      (∀ i : Fin k, Nat.card ↥(G ⊓ Subgroup.normalizer (rep i : Set (GL (Fin n) K))) ∣ Nat.card G) ∧
      S.card = ∑ i ∈ Finset.range k, (if hi : i < k then
          (Nat.card G / Nat.card ↥(G ⊓ Subgroup.normalizer (rep ⟨i, hi⟩ : Set (GL (Fin n) K)))) *
          (associatedElements M G (rep ⟨i, hi⟩)).ncard else 0) := by
  classical
  let SubG := {F : Subgroup (GL (Fin n) K) // F ≤ G}
  have hSubG_fin : Finite SubG := Finite.of_injective (fun F : SubG ↦ F.1.subgroupOf G)
    fun F₁ F₂ h ↦ Subtype.ext (by
      have h1 := congrArg (Subgroup.map G.subtype) h
      rwa [Subgroup.map_subgroupOf_eq_of_le F₁.2, Subgroup.map_subgroupOf_eq_of_le F₂.2] at h1)
  let actSubG : MulAction G SubG :=
    { smul := fun h F ↦ ⟨conjSubgroup h.1 F.1,
        by simpa [conjSubgroup_eq_self_of_mem h.2] using conjSubgroup_mono h.1 F.2⟩
      one_smul := fun F ↦ Subtype.ext (conjSubgroup_one F.1)
      mul_smul := fun h₁ h₂ F ↦ Subtype.ext (conjSubgroup_mul h₁.1 h₂.1 F.1) }
  have hF_le_G : ∀ x : GL (Fin n) K, x ∈ G → x ∉ scalarSubgroup G → associatedFan M G x ≤ G :=
    fun x hxG hxΦ ↦ (centralizer_unique_maximal_mfan G hdiag hIH hM hxG hxΦ).1.1.trans inf_le_left
  let f : GL (Fin n) K → SubG := fun x ↦
    if hx : x ∈ S then ⟨associatedFan M G x, hF_le_G x ((hS_iff x).mp hx).1 ((hS_iff x).mp hx).2.1⟩
    else ⟨⊥, bot_le⟩
  have hfx_mem : ∀ x ∈ S, (f x).1 = associatedFan M G x :=
    fun x hx ↦ by simp only [f, hx, ↓reduceDIte]
  let ℱ_set : Finset SubG := S.image f
  have hℱ_iff : ∀ F : SubG, F ∈ ℱ_set ↔ ∃ x ∈ S, associatedFan M G x = F.1 := fun F ↦ by
    simp only [ℱ_set, Finset.mem_image]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, (hfx_mem x hx).symm.trans (congrArg Subtype.val hEq)⟩,
      fun ⟨x, hx, hEq⟩ ↦ ⟨x, hx, Subtype.ext ((hfx_mem x hx).trans hEq)⟩⟩
  have hℱ_inv : ∀ (h : G) (F : SubG), F ∈ ℱ_set → actSubG.smul h F ∈ ℱ_set := by
    intro h F hF; obtain ⟨x, hxS, hxF⟩ := (hℱ_iff F).mp hF
    obtain ⟨hxG, hxΦ, hxP⟩ := (hS_iff x).mp hxS
    refine (hℱ_iff _).mpr ⟨h.1 * x * h.1⁻¹, (hS_iff _).mpr ⟨(conj_mem_group_iff h.2 x).mpr hxG,
        fun hsc ↦ hxΦ ((conj_mem_scalarSubgroup_iff h.2 x).mp hsc),
        by rw [associatedFan_conj M h.2 x]; exact (hP_conj h.2 (hF_le_G x hxG hxΦ)).mpr hxP⟩,
      by rw [associatedFan_conj M h.2 x, hxF]; rfl⟩
  obtain ⟨k, rep₀, hrep_mem, hrep_orb, hℱ_sum⟩ := @sum_over_orbits G SubG _ _ _ actSubG ℱ_set hℱ_inv
      (fun F : SubG ↦ (associatedElements M G F.1).ncard) (fun h F ↦ associatedElements_conj M h.2)
  have hstab_card : ∀ F : SubG, Nat.card (@MulAction.stabilizer G SubG _ actSubG F) =
        Nat.card ↥(G ⊓ Subgroup.normalizer (F.1 : Set (GL (Fin n) K))) := by
    intro F; let NF := G ⊓ Subgroup.normalizer (F.1 : Set (GL (Fin n) K))
    have hstab : @MulAction.stabilizer G SubG _ actSubG F = NF.subgroupOf G := by
      ext h; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, NF,
        Subgroup.mem_inf, h.2, true_and, Subgroup.mem_normalizer_iff]
      change (⟨conjSubgroup h.1 F.1, _⟩ : SubG) = F ↔ ∀ x, x ∈ F.1 ↔ h.1 * x * h.1⁻¹ ∈ F.1
      rw [Subtype.ext_iff]; dsimp only; refine ⟨fun heq x ↦ ?_, fun hnorm ↦ ?_⟩
      · have h2 : h.1 * x * h.1⁻¹ ∈ conjSubgroup h.1 F.1 ↔ h.1 * x * h.1⁻¹ ∈ F.1 := by rw [heq]
        rwa [mem_conjSubgroup_iff, show h.1⁻¹ * (h.1 * x * h.1⁻¹) * h.1 = x by group] at h2
      · ext x; rw [mem_conjSubgroup_iff, hnorm,
          show h.1 * (h.1⁻¹ * x * h.1) * h.1⁻¹ = x by group]
    rw [hstab, card_sub_eq_of_le NF G inf_le_left]
  refine ⟨k, fun i ↦ (rep₀ i).1, ?_, ?_, ?_⟩
  · intro i; obtain ⟨x, hxS, hxF⟩ := (hℱ_iff (rep₀ i)).mp (hrep_mem i)
    exact ⟨(rep₀ i).2, by dsimp only; rw [← hxF]; exact ((hS_iff x).mp hxS).2.2, x, hxS, hxF⟩
  · intro i; have horb := hrep_orb i; rw [hstab_card, mul_comm] at horb
    exact ⟨Nat.card (@MulAction.orbit G SubG actSubG.toSMul (rep₀ i)), horb.symm⟩
  · have hS_sum_F : S.card = ∑ F ∈ ℱ_set, (associatedElements M G F.1).ncard := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := ℱ_set)
        (fun _ hx ↦ Finset.mem_image_of_mem f hx)]
      refine Finset.sum_congr rfl fun F hF ↦ ?_
      obtain ⟨x₀, hx₀S, hx₀F⟩ := (hℱ_iff F).mp hF
      have hPF : P F.1 := hx₀F ▸ ((hS_iff x₀).mp hx₀S).2.2
      have hfin : (associatedElements M G F.1).Finite := setFinite_of_subset (fun _ hg ↦ hg.1)
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
      · obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx; obtain ⟨hxG, hxΦ, _⟩ := (hS_iff x).mp hxS
        exact hfin.mem_toFinset.mpr
          ⟨hxG, hxΦ, (hfx_mem x hxS).symm.trans (congrArg Subtype.val hfx)⟩
      · obtain ⟨hxG, hxΦ, hxF⟩ := hfin.mem_toFinset.mp hx
        have hxS : x ∈ S := (hS_iff x).mpr ⟨hxG, hxΦ, hxF.symm ▸ hPF⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨hxS, Subtype.ext ((hfx_mem x hxS).trans hxF)⟩, rfl⟩
    rw [hS_sum_F, hℱ_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
    · let NF := G ⊓ Subgroup.normalizer ((rep₀ ⟨i, hi⟩).1 : Set (GL (Fin n) K))
      have horb := hrep_orb ⟨i, hi⟩; rw [hstab_card] at horb
      have := finite_of_le (inf_le_left : NF ≤ G); dsimp only
      rw [show Nat.card (@MulAction.orbit G SubG actSubG.toSMul (rep₀ ⟨i, hi⟩)) =
        Nat.card G / Nat.card NF by rw [← horb, Nat.mul_div_cancel _ (one_le_card_subgroup NF)]]
    · rfl

private lemma fan_le_inf_centralizer {n M : ℕ} {K : Type*} [Field K]
    {G F ℱ : Subgroup (GL (Fin n) K)} (hℱG : ℱ ≤ G) (hFℱ : F ≤ ℱ) (hMℱ : IsMFan M ℱ) :
    ℱ ≤ G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K)) :=
  le_inf hℱG fun _ hx ↦ Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ fan_comm_val hMℱ (hFℱ hy) hx

private lemma fan_inf_centralizer_relIndex_le {n M : ℕ} {K : Type*} [Field K]
    (G F : Subgroup (GL (Fin n) K)) (hMF : IsMFan M F) :
    (G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K))).relIndex
      (G ⊓ Subgroup.normalizer (F : Set (GL (Fin n) K))) ≤ n.factorial := by
  rw [inf_comm G (Subgroup.centralizer _), inf_comm G (Subgroup.normalizer _)]
  exact normalizer_inf_centralizer_relIndex_le_factorial F G
    (IsMFan.isSimultaneouslyDiagonalizable hMF)

private lemma card_S2_eq.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M) (S_2 : Finset (GL (Fin n) K))
    (hS2_iff : ∀ x : GL (Fin n) K, x ∈ S_2 ↔ x ∈ G ∧ x ∉ scalarSubgroup G ∧
        associatedFan M G x ≠ scalarSubgroup G ∧ ¬ IsMaximalMFan M G (associatedFan M G x)) :
    let N₀ := jordanStepFanIndex N_prev n M
    ∃ (k₂ : ℕ) (nu mu : ℕ → ℕ),
      (∀ i < k₂, 1 ≤ nu i ∧ nu i ≤ N₀ ∧ 1 ≤ mu i ∧ mu i ≤ n.factorial * N₀) ∧
      (S_2.card : ℚ) = (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) := by
  classical
  intro N₀; let Φ := scalarSubgroup G
  obtain ⟨k₂, rep₂, hrep₂_mem, hrep₂_dvd, hS2_sum⟩ :=
    sum_over_fan_orbits G hdiag hIH hM (fun F ↦ F ≠ Φ ∧ ¬ IsMaximalMFan M G F)
      (fun hh hFG ↦ and_congr (conjSubgroup_ne_scalarSubgroup_iff hh)
        (not_congr (conjSubgroup_isMaximalMFan_iff hFG hh))) S_2 hS2_iff
  have hrep₂_props : ∀ i : Fin k₂, ∃ ℱ_i : Subgroup (GL (Fin n) K),
      Φ < rep₂ i ∧ rep₂ i < ℱ_i ∧ IsMFan M (rep₂ i) ∧ IsMaximalMFan M G ℱ_i ∧
      ℱ_i.relIndex (G ⊓ Subgroup.centralizer (rep₂ i : Set (GL (Fin n) K))) ≤ N₀ ∧
      1 ≤ (associatedElements M G (rep₂ i)).ncard ∧
      Nat.card ℱ_i ∣ (associatedElements M G (rep₂ i)).ncard ∧
      (associatedElements M G (rep₂ i)).ncard ≤ N₀ * Nat.card ℱ_i := by
    intro i; obtain ⟨hFiG, ⟨hFiΦ, hFimax⟩, x₀, hx₀S2, hx₀F⟩ := hrep₂_mem i
    obtain ⟨hx₀G, hx₀Φ, _, _⟩ := (hS2_iff x₀).mp hx₀S2
    obtain ⟨hmax_c, _, _, hΦ_le_F, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hx₀G hx₀Φ
    have hΦ_lt_F : Φ < rep₂ i := lt_of_le_of_ne (hx₀F ▸ hΦ_le_F) hFiΦ.symm
    have hMF : IsMFan M (rep₂ i) := hx₀F ▸ hmax_c.2.1
    obtain ⟨ℱ_i, hF_le_ℱ, hmax_ℱ, _, _, hidx_cF⟩ :=
      unique_maximal_mfan_of_not_le_scalar G hdiag hIH hM hFiG hMF (not_le_of_gt hΦ_lt_F)
    have hF_lt_ℱ : rep₂ i < ℱ_i := lt_of_le_of_ne hF_le_ℱ (fun h ↦ hFimax (h.symm ▸ hmax_ℱ))
    obtain ⟨hdvd, hle⟩ :=
      card_associated_intermediate_dvd_and_le G hdiag hIH hM hΦ_lt_F hF_lt_ℱ hMF hmax_ℱ
    have hfin_i : (associatedElements M G (rep₂ i)).Finite :=
      setFinite_of_subset (fun _ (hg : _ ∈ associatedElements M G (rep₂ i)) ↦ hg.1)
    exact ⟨ℱ_i, hΦ_lt_F, hF_lt_ℱ, hMF, hmax_ℱ, hidx_cF,
      (Set.ncard_pos hfin_i).mpr ⟨x₀, hx₀G, hx₀Φ, hx₀F⟩, hdvd, hle⟩
  choose ℱ₂_max hΦ_lt_F₂ hF₂_lt_ℱ hMF₂ hmax_ℱ₂ hidx_cF₂ hS₂_pos hS₂_dvd hS₂_le using hrep₂_props
  let nu : ℕ → ℕ := fun i ↦
    if hi : i < k₂ then (associatedElements M G (rep₂ ⟨i, hi⟩)).ncard / Nat.card (ℱ₂_max ⟨i, hi⟩)
    else 1
  let mu : ℕ → ℕ := fun i ↦
    if hi : i < k₂ then
      (ℱ₂_max ⟨i, hi⟩).relIndex (G ⊓ Subgroup.normalizer (rep₂ ⟨i, hi⟩ : Set (GL (Fin n) K)))
    else 1
  have hℱ_le_NF : ∀ idx : Fin k₂,
      ℱ₂_max idx ≤ G ⊓ Subgroup.normalizer (rep₂ idx : Set (GL (Fin n) K)) := fun idx ↦
    (fan_le_inf_centralizer (hmax_ℱ₂ idx).1 (hF₂_lt_ℱ idx).le (hmax_ℱ₂ idx).2.1).trans
      (inf_le_inf_left G (Subgroup.centralizer_le_normalizer _))
  refine ⟨k₂, nu, mu, fun i hi ↦ ?_, ?_⟩
  · have := finite_of_le (hmax_ℱ₂ ⟨i, hi⟩).1
    have hnu_mul : nu i * Nat.card (ℱ₂_max ⟨i, hi⟩) =
        (associatedElements M G (rep₂ ⟨i, hi⟩)).ncard := by
      simp only [nu, hi, ↓reduceDIte]; exact Nat.div_mul_cancel (hS₂_dvd ⟨i, hi⟩)
    have hnu_pos : 1 ≤ nu i := by
      by_contra h0
      have : nu i = 0 := by omega
      rw [this, zero_mul] at hnu_mul; have := hS₂_pos ⟨i, hi⟩; omega
    let CF := G ⊓ Subgroup.centralizer (rep₂ ⟨i, hi⟩ : Set (GL (Fin n) K))
    let NF := G ⊓ Subgroup.normalizer (rep₂ ⟨i, hi⟩ : Set (GL (Fin n) K))
    have := finite_of_le (inf_le_left : NF ≤ G); simp only [mu, hi, ↓reduceDIte]; refine ⟨hnu_pos,
      Nat.le_of_mul_le_mul_right (hnu_mul.le.trans (hS₂_le ⟨i, hi⟩)) (one_le_card_subgroup _),
      one_le_relIndex _ NF, ?_⟩
    rw [← Subgroup.relIndex_mul_relIndex (H := ℱ₂_max ⟨i, hi⟩) (K := CF) (L := NF)
      (fan_le_inf_centralizer (hmax_ℱ₂ ⟨i, hi⟩).1 (hF₂_lt_ℱ ⟨i, hi⟩).le (hmax_ℱ₂ ⟨i, hi⟩).2.1)
      (inf_le_inf_left G (Subgroup.centralizer_le_normalizer _)), mul_comm]
    exact Nat.mul_le_mul (fan_inf_centralizer_relIndex_le G _ (hMF₂ ⟨i, hi⟩)) (hidx_cF₂ ⟨i, hi⟩)
  · rw [hS2_sum, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    have hi : i < k₂ := Finset.mem_range.mp hi_mem; simp only [hi, ↓reduceDIte, nu, mu]
    have := finite_of_le (inf_le_left :
      G ⊓ Subgroup.normalizer (rep₂ ⟨i, hi⟩ : Set (GL (Fin n) K)) ≤ G)
    have hS_card : ((associatedElements M G (rep₂ ⟨i, hi⟩)).ncard : ℚ) =
        (((associatedElements M G (rep₂ ⟨i, hi⟩)).ncard / Nat.card (ℱ₂_max ⟨i, hi⟩) : ℕ) : ℚ) *
          (Nat.card (ℱ₂_max ⟨i, hi⟩) : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel (hS₂_dvd ⟨i, hi⟩)).symm
    rw [Nat.cast_mul, hS_card, ← mul_assoc, mul_right_comm _ _ (Nat.card (ℱ₂_max ⟨i, hi⟩) : ℚ),
      rat_orbit_mul_card (hℱ_le_NF ⟨i, hi⟩) (hrep₂_dvd ⟨i, hi⟩)]; ring

private lemma card_S3_eq.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M) (S_3 : Finset (GL (Fin n) K))
    (hS3_iff : ∀ x : GL (Fin n) K, x ∈ S_3 ↔ x ∈ G ∧ x ∉ scalarSubgroup G ∧
        associatedFan M G x ≠ scalarSubgroup G ∧ IsMaximalMFan M G (associatedFan M G x)) :
    let Φ := scalarSubgroup G; let g := Φ.relIndex G; let N₀ := jordanStepFanIndex N_prev n M
    ∃ (k₃ : ℕ) (omega q : ℕ → ℕ) (ℱ : ℕ → Subgroup (GL (Fin n) K)),
      (∀ i < k₃, 1 ≤ omega i ∧ omega i ≤ n.factorial ∧ 2 * omega i ≤ q i ∧ q i ∣ g ∧
        IsMaximalMFan M G (ℱ i) ∧ Φ < ℱ i ∧
        omega i = (G ⊓ Subgroup.centralizer (ℱ i : Set (GL (Fin n) K))).relIndex
          (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ∧
        q i = Φ.relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ∧
        (ℱ i).relIndex (G ⊓ Subgroup.centralizer (ℱ i : Set (GL (Fin n) K))) ≤ N₀ ∧
        (ℱ i).relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ≤
          n.factorial * N₀) ∧
      (S_3.card : ℚ) =
        (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₃, (1 / (omega i : ℚ) - 1 / (q i : ℚ))) := by
  classical
  intro Φ g N₀; obtain ⟨k₃, rep₃, hrep₃_mem, hrep₃_dvd, hS3_sum⟩ :=
    sum_over_fan_orbits G hdiag hIH hM (fun F ↦ F ≠ Φ ∧ IsMaximalMFan M G F)
      (fun hh hFG ↦ and_congr (conjSubgroup_ne_scalarSubgroup_iff hh)
        (conjSubgroup_isMaximalMFan_iff hFG hh)) S_3 hS3_iff
  have hrep₃_props : ∀ i : Fin k₃, Φ < rep₃ i ∧ IsMaximalMFan M G (rep₃ i) ∧
      (associatedElements M G (rep₃ i)).ncard =
        Nat.card ↥(G ⊓ Subgroup.centralizer (rep₃ i : Set (GL (Fin n) K))) - Nat.card Φ ∧
      (rep₃ i).relIndex (G ⊓ Subgroup.centralizer (rep₃ i : Set (GL (Fin n) K))) ≤ N₀ := by
    intro i; obtain ⟨_, ⟨hFiΦ, hmax⟩, _⟩ := hrep₃_mem i
    obtain ⟨hΦ_lt, _, hcard_eq, hidx_c⟩ := card_associated_maximal_eq G hdiag hIH hM hmax hFiΦ
    exact ⟨hΦ_lt, hmax, hcard_eq, hidx_c⟩
  let ℱ : ℕ → Subgroup (GL (Fin n) K) := fun i ↦ if hi : i < k₃ then rep₃ ⟨i, hi⟩ else Φ
  let omega : ℕ → ℕ := fun i ↦
    if hi : i < k₃ then (G ⊓ Subgroup.centralizer (rep₃ ⟨i, hi⟩ : Set (GL (Fin n) K))).relIndex
        (G ⊓ Subgroup.normalizer (rep₃ ⟨i, hi⟩ : Set (GL (Fin n) K))) else 1
  let q : ℕ → ℕ := fun i ↦
    if hi : i < k₃ then Φ.relIndex (G ⊓ Subgroup.normalizer (rep₃ ⟨i, hi⟩ : Set (GL (Fin n) K)))
    else 2
  refine ⟨k₃, omega, q, ℱ, fun i hi ↦ ?_, ?_⟩
  · simp only [omega, q, ℱ, hi, ↓reduceDIte]
    let ℱi := rep₃ ⟨i, hi⟩
    obtain ⟨hΦ_lt_ℱi, hmax_ℱi, _, hidx_cℱi⟩ := hrep₃_props ⟨i, hi⟩
    let CF := G ⊓ Subgroup.centralizer (ℱi : Set (GL (Fin n) K))
    let NF := G ⊓ Subgroup.normalizer (ℱi : Set (GL (Fin n) K))
    have := finite_of_le (inf_le_left : NF ≤ G); have := finite_of_le (inf_le_left : CF ≤ G)
    have := finite_of_le (hrep₃_mem ⟨i, hi⟩).1
    have hℱi_le_CF : ℱi ≤ CF := fan_le_inf_centralizer (hrep₃_mem ⟨i, hi⟩).1 le_rfl hmax_ℱi.2.1
    have hCF_le_NF : CF ≤ NF := inf_le_inf_left G (Subgroup.centralizer_le_normalizer _)
    have hΦ_le_CF : Φ ≤ CF := hΦ_lt_ℱi.le.trans hℱi_le_CF
    have hΦ_ℱi_ge2 : 2 ≤ Φ.relIndex ℱi := by
      have hne1 : Φ.relIndex ℱi ≠ 1 := fun h1 ↦ by
        rw [Subgroup.relIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff'] at h1
        exact ne_of_lt hΦ_lt_ℱi
          (le_antisymm hΦ_lt_ℱi.le fun x hx ↦ (h1 ⟨x, hx⟩ : (⟨x, hx⟩ : ℱi) ∈ Φ.subgroupOf ℱi))
      have := one_le_relIndex Φ ℱi; omega
    have hΦ_CF_ge2 : 2 ≤ Φ.relIndex CF := by
      have hmul := relIndex_mul_relIndex_of_le hΦ_lt_ℱi.le hℱi_le_CF
      have := one_le_relIndex ℱi CF; nlinarith only [hmul, this, hΦ_ℱi_ge2]
    have hω_le : CF.relIndex NF ≤ n.factorial := fan_inf_centralizer_relIndex_le G ℱi hmax_ℱi.2.1
    refine ⟨one_le_relIndex CF NF, hω_le, ?_,
      ⟨NF.relIndex G, (relIndex_mul_relIndex_of_le (hΦ_le_CF.trans hCF_le_NF) inf_le_left).symm⟩,
      hmax_ℱi, hΦ_lt_ℱi, trivial, trivial, hidx_cℱi, ?_⟩
    · rw [← relIndex_mul_relIndex_of_le hΦ_le_CF hCF_le_NF]
      exact Nat.mul_le_mul_right _ hΦ_CF_ge2
    · rw [← relIndex_mul_relIndex_of_le hℱi_le_CF hCF_le_NF, mul_comm]
      exact Nat.mul_le_mul hω_le hidx_cℱi
  · rw [hS3_sum, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
    have hi : i < k₃ := Finset.mem_range.mp hi_mem; simp only [hi, ↓reduceDIte, omega, q]
    let idx : Fin k₃ := ⟨i, hi⟩; let ℱi := rep₃ idx
    obtain ⟨hΦ_lt_ℱi, hmax_ℱi, hcard_S3, _⟩ := hrep₃_props idx
    let CF := G ⊓ Subgroup.centralizer (ℱi : Set (GL (Fin n) K))
    let NF := G ⊓ Subgroup.normalizer (ℱi : Set (GL (Fin n) K))
    have := finite_of_le (inf_le_left : NF ≤ G); have := finite_of_le (inf_le_left : CF ≤ G)
    have hCF_le_NF : CF ≤ NF := inf_le_inf_left G (Subgroup.centralizer_le_normalizer _)
    have hΦ_le_CF : Φ ≤ CF :=
      hΦ_lt_ℱi.le.trans (fan_le_inf_centralizer (hrep₃_mem idx).1 le_rfl hmax_ℱi.2.1)
    rw [hcard_S3, Nat.cast_mul, Nat.cast_sub (natCard_le_of_le hΦ_le_CF), mul_sub,
      rat_orbit_mul_card hCF_le_NF (hrep₃_dvd idx),
      rat_orbit_mul_card (hΦ_le_CF.trans hCF_le_NF) (hrep₃_dvd idx), ← mul_sub]

/-- Proposition `\ref{jor}` (lines 378–412): Jordan's fundamental equation for a finite subgroup
`G ≤ GL (Fin n) K` (`2 ≤ n`) of diagonalizable elements. Setting `Φ := scalarSubgroup G`,
`g := Φ.relIndex G = Nat.card G / Nat.card Φ`, and `N₀ := jordanStepFanIndex N_prev n M`,
enumerating `G` according to the associated `M`-fans `F_g` yields Eqs. `\eqref{fund}`,
`\eqref{eq}`, and `\eqref{nn}`:
$$\frac{1}{g} = \sum_{i=1}^{k_3} \frac{1}{q_i} - \frac{b}{a}$$
with conjugacy-orbit maximal `M`-fan representatives `ℱ i` (`i < k₃`), `q_i ∣ g`,
`q_i ≥ 2 * ω_i ≥ 2`, `k₁ + k₂ + k₃ ≤ 2 * n! * N₀`, and explicit bounds on `a` and `|b|`
depending solely on `n` and `N₀`. -/
theorem jordan_fundamental_equation.{u} {n M : ℕ} {K : Type u} [Field K]
    (hn : 2 ≤ n) (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M) :
    let Φ := scalarSubgroup G
    let g := Φ.relIndex G
    let N₀ := jordanStepFanIndex N_prev n M
    ∃ (k₁ k₂ k₃ : ℕ) (lam nu mu omega q : ℕ → ℕ)
      (ℱ : ℕ → Subgroup (GL (Fin n) K)) (a : ℕ) (b : ℤ),
      1 ≤ g ∧
      g = Nat.card G / Nat.card Φ ∧
      (∀ i < k₁, 1 ≤ lam i ∧ lam i ≤ n * N₀) ∧
      (∀ i < k₂, 1 ≤ nu i ∧ nu i ≤ N₀ ∧ 1 ≤ mu i ∧ mu i ≤ n.factorial * N₀) ∧
      (∀ i < k₃, 1 ≤ omega i ∧ omega i ≤ n.factorial ∧ 2 * omega i ≤ q i ∧ q i ∣ g ∧
        IsMaximalMFan M G (ℱ i) ∧ Φ < ℱ i ∧
        omega i = (G ⊓ Subgroup.centralizer (ℱ i : Set (GL (Fin n) K))).relIndex
          (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ∧
        q i = Φ.relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ∧
        (ℱ i).relIndex (G ⊓ Subgroup.centralizer (ℱ i : Set (GL (Fin n) K))) ≤ N₀ ∧
        (ℱ i).relIndex (G ⊓ Subgroup.normalizer (ℱ i : Set (GL (Fin n) K))) ≤
          n.factorial * N₀) ∧
      k₁ + k₂ + k₃ ≤ 2 * n.factorial * N₀ ∧
      1 ≤ a ∧ a ≤ (n.factorial * N₀).factorial ∧
      b.natAbs ≤ (n.factorial * N₀).factorial * (2 * n.factorial * N₀ ^ 2 + 1) ∧
      Nat.Coprime b.natAbs a ∧
      (Nat.card G : ℚ) = (Nat.card Φ : ℚ) +
        (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) +
        (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) +
        (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₃, (1 / (omega i : ℚ) - 1 / (q i : ℚ))) ∧
      (g : ℚ) * ((b : ℚ) / (a : ℚ)) = (∑ i ∈ Finset.range k₃, (g : ℚ) * (1 / (q i : ℚ))) - 1 ∧
      1 / (g : ℚ) = (∑ i ∈ Finset.range k₃, 1 / (q i : ℚ)) - (b : ℚ) / (a : ℚ) := by
  classical
  intro Φ g N₀; have hΦ_le_G : Φ ≤ G := inf_le_right; have := finite_of_le hΦ_le_G
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype Φ := Fintype.ofFinite Φ
  have hG_pos : 0 < Nat.card G := one_le_card_subgroup G
  have hΦ_pos : 0 < Nat.card Φ := one_le_card_subgroup Φ
  have hg_pos : 1 ≤ g := one_le_relIndex Φ G; have hN₀_pos : 1 ≤ N₀ :=
    one_le_jordanStepFanIndex hn (two_le_of_jordanStepM_le hM) (fun r hr0 hrn ↦ (hIH r hr0 hrn).2.1)
  have hG_eq_gΦ : Nat.card G = g * Nat.card Φ := (relIndex_mul_card_of_le hΦ_le_G).symm
  let S_G : Finset (GL (Fin n) K) := Finset.univ.image (Subtype.val : G → GL (Fin n) K)
  let S_Φ := S_G.filter (fun x ↦ x ∈ Φ)
  let S_1 := S_G.filter (fun x ↦ x ∉ Φ ∧ associatedFan M G x = Φ)
  let S_2 := S_G.filter (fun x ↦ x ∉ Φ ∧ associatedFan M G x ≠ Φ ∧
    ¬ IsMaximalMFan M G (associatedFan M G x))
  let S_3 := S_G.filter (fun x ↦ x ∉ Φ ∧ associatedFan M G x ≠ Φ ∧
    IsMaximalMFan M G (associatedFan M G x))
  have hSG_mem : ∀ x, x ∈ S_G ↔ x ∈ G := fun x ↦ by
    simp only [S_G, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists, exists_prop,
      exists_eq_right]
  have hS_G_card : S_G.card = Nat.card G := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have hS_Φ_card : S_Φ.card = Nat.card Φ := by
    rw [Nat.card_eq_fintype_card]; refine Finset.card_bij
      (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : Φ)) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, Finset.mem_filter.mpr ⟨(hSG_mem x.1).mpr (hΦ_le_G x.2), x.2⟩, rfl⟩)
  have hpart : Nat.card G = Nat.card Φ + S_1.card + S_2.card + S_3.card := by
    rw [← hS_G_card, ← hS_Φ_card]; have h1 : S_G = S_Φ ∪ (S_1 ∪ (S_2 ∪ S_3)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, S_Φ, S_1, S_2, S_3]
      refine ⟨fun hx ↦ ?_, by rintro (h | h | h | h) <;> exact h.1⟩
      by_cases hxΦ : x ∈ Φ; · exact Or.inl ⟨hx, hxΦ⟩
      by_cases hFΦ : associatedFan M G x = Φ; · exact Or.inr (Or.inl ⟨hx, hxΦ, hFΦ⟩)
      by_cases hFmax : IsMaximalMFan M G (associatedFan M G x)
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hxΦ, hFΦ, hFmax⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hxΦ, hFΦ, hFmax⟩))
    have hd1 : Disjoint S_Φ (S_1 ∪ (S_2 ∪ S_3)) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, S_Φ, S_1, S_2, S_3] at hx1 hx2
      rcases hx2 with h | h | h <;> exact h.2.1 hx1.2
    have hd2 : Disjoint S_1 (S_2 ∪ S_3) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, S_1, S_2, S_3] at hx1 hx2
      rcases hx2 with h | h <;> exact h.2.2.1 hx1.2.2
    have hd3 : Disjoint S_2 S_3 := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_filter.mp hx1).2.2.2 (Finset.mem_filter.mp hx2).2.2.2
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3]; omega
  obtain ⟨k₁, lam, hlam_bounds, hS1_Q⟩ :=
    card_S1_eq hn G hdiag hIH hM S_1 (fun x ↦ by simp only [S_1, Finset.mem_filter, hSG_mem]; rfl)
  obtain ⟨k₂, nu, mu, hnu_mu_bounds, hS2_Q⟩ :=
    card_S2_eq G hdiag hIH hM S_2 (fun x ↦ by simp only [S_2, Finset.mem_filter, hSG_mem]; rfl)
  obtain ⟨k₃, omega, q, ℱ, homega_q_bounds, hS3_Q⟩ :=
    card_S3_eq G hdiag hIH hM S_3 (fun x ↦ by simp only [S_3, Finset.mem_filter, hSG_mem]; rfl)
  have hfund : (Nat.card G : ℚ) = (Nat.card Φ : ℚ) +
      (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) +
      (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) +
      (Nat.card G : ℚ) * (∑ i ∈ Finset.range k₃, (1 / (omega i : ℚ) - 1 / (q i : ℚ))) := by
    have hp : (Nat.card G : ℚ) = (Nat.card Φ : ℚ) + (S_1.card : ℚ) + (S_2.card : ℚ) +
      (S_3.card : ℚ) := by exact_mod_cast hpart
    rwa [hS1_Q, hS2_Q, hS3_Q] at hp
  have hG_rat_pos : (0 : ℚ) < (Nat.card G : ℚ) := Nat.cast_pos.mpr hG_pos
  have hdiv : 1 = (Nat.card Φ : ℚ) / (Nat.card G : ℚ) + (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) +
      (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) +
      (∑ i ∈ Finset.range k₃, (1 / (omega i : ℚ) - 1 / (q i : ℚ))) := by
    have h1 := congrArg (fun x : ℚ ↦ x / (Nat.card G : ℚ)) hfund
    simpa only [div_self hG_rat_pos.ne', add_div, mul_div_cancel_left₀ _ hG_rat_pos.ne'] using h1
  let B : ℕ := n.factorial * N₀; have hn_le_fac : n ≤ n.factorial := Nat.self_le_factorial n
  have hk_bound : k₁ + k₂ + k₃ ≤ 2 * n.factorial * N₀ := by
    have hsum_ge : ∀ (k : ℕ) (f : ℕ → ℚ), (∀ i < k, 1 / ((2 * n.factorial * N₀ : ℕ) : ℚ) ≤ f i) →
        ((k : ℕ) : ℚ) / ((2 * n.factorial * N₀ : ℕ) : ℚ) ≤ ∑ i ∈ Finset.range k, f i :=
      fun k f hf ↦ by
        simpa [div_eq_mul_inv] using Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_range.mp hi)
    have hsum1 := hsum_ge k₁ (fun i ↦ 1 / (lam i : ℚ)) fun i hi ↦
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (hlam_bounds i hi).1) (Nat.cast_le.mpr
        ((hlam_bounds i hi).2.trans ((Nat.mul_le_mul_right N₀ hn_le_fac).trans (by nlinarith))))
    have hsum2 := hsum_ge k₂ (fun i ↦ (nu i : ℚ) / (mu i : ℚ)) fun i hi ↦
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hnu_mu_bounds i hi).2.2.1)
        (Nat.cast_le.mpr ((hnu_mu_bounds i hi).2.2.2.trans (by nlinarith)))).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast (hnu_mu_bounds i hi).1) (Nat.cast_nonneg _))
    have hsum3 := hsum_ge k₃ (fun i ↦ 1 / (omega i : ℚ) - 1 / (q i : ℚ)) fun i hi ↦ by
      have hoq := homega_q_bounds i hi
      have hω_pos : (0 : ℚ) < (omega i : ℚ) := Nat.cast_pos.mpr hoq.1
      have h2ω_pos : 0 < 2 * omega i := by have := hoq.1; omega
      calc 1 / ((2 * n.factorial * N₀ : ℕ) : ℚ)
          ≤ 1 / ((2 * omega i : ℕ) : ℚ) := one_div_le_one_div_of_le (Nat.cast_pos.mpr h2ω_pos)
            (Nat.cast_le.mpr ((Nat.mul_le_mul_left 2 hoq.2.1).trans
              (Nat.le_mul_of_pos_right _ hN₀_pos)))
        _ = 1 / (omega i : ℚ) - 1 / ((2 * omega i : ℕ) : ℚ) := by
            push_cast; field_simp [hω_pos.ne']; ring
        _ ≤ 1 / (omega i : ℚ) - 1 / (q i : ℚ) := sub_le_sub_left
            (one_div_le_one_div_of_le (Nat.cast_pos.mpr h2ω_pos) (Nat.cast_le.mpr hoq.2.2.1)) _
    have hlt1 : ((k₁ + k₂ + k₃ : ℕ) : ℚ) / ((2 * n.factorial * N₀ : ℕ) : ℚ) < 1 := by
      have hΦ_div_pos : (0 : ℚ) < (Nat.card Φ : ℚ) / (Nat.card G : ℚ) :=
        div_pos (Nat.cast_pos.mpr hΦ_pos) hG_rat_pos
      rw [Nat.cast_add, Nat.cast_add, add_div, add_div]; linarith
    exact (Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr (by positivity))).mp hlt1)).le
  let r : ℚ := (∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ)) +
    (∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ)) +
    (∑ i ∈ Finset.range k₃, 1 / (omega i : ℚ)) - 1
  let b : ℤ := r.num; let a : ℕ := r.den; have hba_eq : (b : ℚ) / (a : ℚ) = r := Rat.num_div_den r
  have ha_pos : 1 ≤ a := r.pos; have hcop : Nat.Coprime b.natAbs a := r.reduced
  have ha_le : a ≤ B.factorial := by
    let D : ℕ := B.factorial
    have h_int_inv : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i < k, 1 ≤ f i ∧ f i ≤ B) →
        ∃ z : ℤ, (z : ℚ) = (D : ℚ) * ∑ i ∈ Finset.range k, 1 / (f i : ℚ) := fun k f hf ↦
      ⟨∑ i ∈ Finset.range k, ((D / f i : ℕ) : ℤ), by
        rw [Finset.mul_sum, Int.cast_sum]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
        have hfi := hf i (Finset.mem_range.mp hi_mem)
        have hmul : (f i : ℚ) * ((D / f i : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_factorial hfi.1 hfi.2)
        simp only [Int.cast_natCast]; field_simp [(Nat.cast_pos.mpr hfi.1).ne']; linarith⟩
    obtain ⟨z₁, hz₁⟩ := h_int_inv k₁ lam fun i hi ↦
      ⟨(hlam_bounds i hi).1, (hlam_bounds i hi).2.trans (Nat.mul_le_mul_right N₀ hn_le_fac)⟩
    obtain ⟨z₃, hz₃⟩ := h_int_inv k₃ omega fun i hi ↦ ⟨(homega_q_bounds i hi).1,
      (homega_q_bounds i hi).2.1.trans (Nat.le_mul_of_pos_right _ hN₀_pos)⟩
    obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℤ,
        (z₂ : ℚ) = (D : ℚ) * ∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ) :=
      ⟨∑ i ∈ Finset.range k₂, ((nu i * (D / mu i) : ℕ) : ℤ), by
        rw [Finset.mul_sum, Int.cast_sum]; refine Finset.sum_congr rfl fun i hi_mem ↦ ?_
        have hnm := hnu_mu_bounds i (Finset.mem_range.mp hi_mem)
        have hmul : (mu i : ℚ) * ((D / mu i : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_factorial hnm.2.2.1 hnm.2.2.2)
        simp only [Nat.cast_mul]; field_simp [(Nat.cast_pos.mpr hnm.2.2.1).ne']
        calc ((nu i * (D / mu i) : ℕ) : ℚ) * (mu i : ℚ)
            = (nu i : ℚ) * ((mu i : ℚ) * ((D / mu i : ℕ) : ℚ)) := by push_cast; ring
          _ = (D : ℚ) * (nu i : ℚ) := by rw [hmul]; ring⟩
    let z : ℤ := z₁ + z₂ + z₃ - (D : ℤ); have hz_eq : (z : ℚ) = (D : ℚ) * r := by
      simp only [z, r, Int.cast_sub, Int.cast_add, Int.cast_natCast, hz₁, hz₂, hz₃]; ring
    have ha_ne : (a : ℚ) ≠ 0 := (Nat.cast_pos.mpr ha_pos).ne'
    have hcross : (b : ℤ) * (D : ℤ) = (z : ℤ) * (a : ℤ) := Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      calc (b : ℚ) * (D : ℚ) = ((b : ℚ) / (a : ℚ)) * (a : ℚ) * (D : ℚ) := by field_simp [ha_ne]
        _ = (z : ℚ) * (a : ℚ) := by rw [hba_eq, mul_comm (r * _), ← mul_assoc, hz_eq])
    have hnat : b.natAbs * D = z.natAbs * a := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hcross
    exact Nat.le_of_dvd (Nat.factorial_pos B)
      (hcop.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by rw [hnat, mul_comm]⟩)
  have hb_le : b.natAbs ≤ B.factorial * (2 * n.factorial * N₀ ^ 2 + 1) := by
    let U : ℕ := 2 * n.factorial * N₀ ^ 2; have hr_lower : (-1 : ℚ) ≤ r := by
      dsimp only [r]; linarith [Finset.sum_nonneg (s := Finset.range k₁)
          (fun i _ ↦ (by positivity : (0 : ℚ) ≤ 1 / (lam i : ℚ))),
        Finset.sum_nonneg (s := Finset.range k₂)
          (fun i _ ↦ (by positivity : (0 : ℚ) ≤ (nu i : ℚ) / (mu i : ℚ))),
        Finset.sum_nonneg (s := Finset.range k₃)
          (fun i _ ↦ (by positivity : (0 : ℚ) ≤ 1 / (omega i : ℚ)))]
    have hr_upper : r ≤ (U : ℚ) := by
      have h1 : ∑ i ∈ Finset.range k₁, 1 / (lam i : ℚ) ≤ (k₁ : ℚ) :=
        (Finset.sum_le_sum fun i hi_mem ↦ div_le_one_of_le₀
          (by exact_mod_cast (hlam_bounds i (Finset.mem_range.mp hi_mem)).1)
          (Nat.cast_nonneg _)).trans (by simp)
      have h2 : ∑ i ∈ Finset.range k₂, (nu i : ℚ) / (mu i : ℚ) ≤ (k₂ : ℚ) * (N₀ : ℚ) :=
        (Finset.sum_le_sum (g := fun _ ↦ (N₀ : ℚ)) fun i hi_mem ↦ by
          have hnm := hnu_mu_bounds i (Finset.mem_range.mp hi_mem)
          exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hnm.2.2.1)).trans
            (by exact_mod_cast hnm.2.1)).trans (by simp)
      have h3 : ∑ i ∈ Finset.range k₃, 1 / (omega i : ℚ) ≤ (k₃ : ℚ) :=
        (Finset.sum_le_sum fun i hi_mem ↦ one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1)
          (by exact_mod_cast (homega_q_bounds i (Finset.mem_range.mp hi_mem)).1)).trans (by simp)
      have hk_rat : (k₁ : ℚ) + (k₂ : ℚ) * (N₀ : ℚ) + (k₃ : ℚ) ≤ (U : ℚ) := by
        exact_mod_cast (show k₁ + k₂ * N₀ + k₃ ≤ U by
          have := Nat.mul_le_mul_right N₀ hk_bound
          dsimp only [U]; nlinarith [hk_bound, this, hN₀_pos])
      dsimp only [r]; linarith
    have habs_le : |(b : ℚ)| ≤ (a : ℚ) * ((U + 1 : ℕ) : ℚ) := by
      rw [show (b : ℚ) = r * (a : ℚ) by rw [← hba_eq, div_mul_cancel₀ _
        (Nat.cast_pos.mpr ha_pos).ne'], abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg a)]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (Nat.cast_nonneg a) <;>
        (push_cast; linarith)
    have habs_eq : ((b.natAbs : ℕ) : ℚ) = |(b : ℚ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact Nat.cast_le.mp (habs_eq.trans_le (by
      rw [Nat.cast_mul]; exact habs_le.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le) (Nat.cast_nonneg _))))
  have heq : (g : ℚ) * ((b : ℚ) / (a : ℚ)) =
      (∑ i ∈ Finset.range k₃, (g : ℚ) * (1 / (q i : ℚ))) - 1 := by
    rw [hba_eq]
    have hg_phi : (g : ℚ) * ((Nat.card Φ : ℚ) / (Nat.card G : ℚ)) = 1 := by
      rw [show (Nat.card G : ℚ) = (g : ℚ) * (Nat.card Φ : ℚ) by exact_mod_cast hG_eq_gΦ]
      field_simp [(Nat.cast_pos.mpr hΦ_pos).ne', (Nat.cast_pos.mpr hg_pos).ne']
    have h1 := congrArg (fun x : ℚ ↦ (g : ℚ) * x) hdiv
    simp only [mul_one, mul_add, hg_phi, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum] at h1
    simp only [r, mul_sub, mul_add, mul_one, Finset.mul_sum]; linarith
  have hnn : 1 / (g : ℚ) = (∑ i ∈ Finset.range k₃, 1 / (q i : ℚ)) - (b : ℚ) / (a : ℚ) := by
    have hg_ne : (g : ℚ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
    have h1 := congrArg (fun x : ℚ ↦ x / (g : ℚ)) heq
    simp only [mul_div_cancel_left₀ ((b : ℚ) / (a : ℚ)) hg_ne, sub_div, Finset.sum_div,
      mul_div_cancel_left₀ (1 / (q _ : ℚ)) hg_ne] at h1
    linarith
  exact ⟨k₁, k₂, k₃, lam, nu, mu, omega, q, ℱ, a, b, hg_pos,
    by rw [hG_eq_gΦ, Nat.mul_div_cancel g hΦ_pos], hlam_bounds, hnu_mu_bounds, homega_q_bounds,
    hk_bound, ha_pos, ha_le, hb_le, hcop, hfund, heq, hnn⟩

/-- Normalizer saturation (Section 4, line 441): if a maximal `M`-fan `ℱ` of `G` contains
`scalarSubgroup G` and satisfies `(scalarSubgroup G).relIndex (G ⊓ Subgroup.normalizer ℱ) =
(scalarSubgroup G).relIndex G`, then `G` normalizes `ℱ` (`G ≤ Subgroup.normalizer ℱ`), `ℱ` is
abelian, and `ℱ.relIndex G = ℱ.relIndex (G ⊓ Subgroup.normalizer ℱ)`. -/
theorem normal_and_relIndex_le_of_q_eq_g {n M B : ℕ} {K : Type*} [Field K]
    (G ℱ : Subgroup (GL (Fin n) K)) [Finite G]
    (hmax : IsMaximalMFan M G ℱ) (hΦ_le_ℱ : scalarSubgroup G ≤ ℱ)
    (hq_eq : (scalarSubgroup G).relIndex (G ⊓ Subgroup.normalizer (ℱ : Set (GL (Fin n) K))) =
      (scalarSubgroup G).relIndex G)
    (hidx_NF : ℱ.relIndex (G ⊓ Subgroup.normalizer (ℱ : Set (GL (Fin n) K))) ≤ B) :
    ℱ ≤ G ∧ IsMulCommutative ℱ ∧ G ≤ Subgroup.normalizer (ℱ : Set (GL (Fin n) K)) ∧
      ℱ.relIndex G ≤ B := by
  let Φ := scalarSubgroup G
  let NF := G ⊓ Subgroup.normalizer (ℱ : Set (GL (Fin n) K))
  have hNF_le_G : NF ≤ G := inf_le_left
  have := finite_of_le hNF_le_G
  have hℱ_le_NF : ℱ ≤ NF :=
    (fan_le_inf_centralizer hmax.1 le_rfl hmax.2.1).trans
      (inf_le_inf_left G (Subgroup.centralizer_le_normalizer _))
  have hΦ_le_NF : Φ ≤ NF := hΦ_le_ℱ.trans hℱ_le_NF
  have hmul := relIndex_mul_relIndex_of_le hΦ_le_NF hNF_le_G
  rw [hq_eq] at hmul
  have hNF_idx : NF.relIndex G = 1 :=
    Nat.eq_of_mul_eq_mul_left (one_le_relIndex Φ G) (hmul.trans (mul_one _).symm)
  have htop : NF.subgroupOf G = ⊤ := Subgroup.index_eq_one.mp hNF_idx
  refine ⟨hmax.1, IsMFan.isMulCommutative hmax.2.1, fun g hg ↦ ?_, ?_⟩
  · have hgNF : g ∈ NF :=
      Subgroup.mem_subgroupOf.mp (htop.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : G))
    exact hgNF.2
  · rw [← relIndex_mul_relIndex_of_le hℱ_le_NF hNF_le_G, hNF_idx, mul_one]
    exact hidx_NF

end FundamentalEquation

end Papers.arxiv_2305_00722
