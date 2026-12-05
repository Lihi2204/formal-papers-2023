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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2305_00722.EquivalenceLemma

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reducible Step and Associated $M$-Fans

Formalization of the inductive setup, reducible decomposition step, and Lemmas `\ref{max}`,
`\ref{max0}`, `\ref{enef}`, and `\ref{maxfan}` in Section 3 (`\label{sec3}`, lines 273–334) of
Emmanuel Breuillard's exposition of Jordan's original proof of his theorem on finite subgroups of
$\mathrm{GL}_n(\mathbb{C})$ (`arXiv:2305.00722`), proved under standard Lean axioms:

1. **Inductive hypothesis & step constants**: `JordanIndHyp`, `jordanStepRed`, `jordanStepNCent`,
   `jordanStepM`, and `jordanStepFanIndex` (with base cases at dimensions $0$ and $1$, and the
   product centralizer index bound $N_{\mathrm{cent}}(n) = \max_{0 < r < n} N(r) N(n - r)$).
2. **Reducible decomposition step**: `exists_normal_abelian_of_block_proj`,
   `reducible_unique_maximal_mfan_of_block_proj`, and `reducible_unique_maximal_mfan`.
3. **Associated $M$-fan $F_g$ of non-scalar elements** (Lemma `\ref{max}`, Eq. `\eqref{borne}`):
   `associatedFan`, `IsAssociatedWith`, `associatedFan_conj`, and
   `centralizer_unique_maximal_mfan`.
4. **Unique maximal $M$-fan above a non-scalar fan** (Lemma `\ref{max0}`):
   `unique_maximal_mfan_of_not_le_scalar`.
5. **Coset counting for intermediate and maximal fans** (Lemmas `\ref{enef}` and `\ref{maxfan}`):
   `card_associated_intermediate_dvd_and_le` and `card_associated_maximal_eq`.
-/

public section

namespace Papers.arxiv_2305_00722

open Matrix
open scoped BigOperators

/-! ### 1. Inductive hypothesis predicate and step constants -/

section InductionSetup

/-- Inductive hypothesis at dimension `m` with constants `(M_m, N_m)`:
`2 ≤ M_m`, `1 ≤ N_m`, and for every field `K : Type u` and every finite subgroup
`H ≤ GL (Fin m) K` whose elements are all diagonalizable over `K`, `H` admits a unique
maximal `M_m`-fan `ℱ ≤ H` and `[H : ℱ] ≤ N_m`. -/
@[expose] def JordanIndHyp.{u} (m M_m N_m : ℕ) : Prop :=
  2 ≤ M_m ∧ 1 ≤ N_m ∧ ∀ (K : Type u) [Field K] (H : Subgroup (GL (Fin m) K)) [Finite H],
      (∀ h ∈ H, (h : Matrix (Fin m) (Fin m) K).IsDiagonalizable) →
      ∃ ℱ : Subgroup (GL (Fin m) K), IsMaximalMFan M_m H ℱ ∧
        (∀ F' : Subgroup (GL (Fin m) K), IsMaximalMFan M_m H F' → F' = ℱ) ∧
        ℱ.relIndex H ≤ N_m

/-- Base case of `JordanIndHyp` at dimension `0` with `M = 2`, `N = 1`. -/
theorem jordanIndHyp_zero.{u} : JordanIndHyp.{u} 0 2 1 := by
  refine ⟨le_rfl, le_rfl, fun K _ H _ _ ↦ ⟨⊥, ?_, ?_, ?_⟩⟩
  · refine ⟨bot_le, ⟨le_rfl, 1, fun f hf ↦ ?_, fun i _ ↦ Fin.elim0 i⟩, fun F' _ _ _ ↦ ?_⟩
    · rw [conjSubgroup_one, Subgroup.mem_bot] at hf; exact ⟨1, hf.trans glDiagonal_one.symm⟩
    · ext x; exact ⟨fun _ ↦ Subsingleton.elim x 1 ▸ F'.one_mem,
        fun _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1)⟩
  · intro F' _; ext x; exact ⟨fun _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim x 1),
      fun _ ↦ Subsingleton.elim x 1 ▸ F'.one_mem⟩
  · apply le_of_eq; rw [Subgroup.relIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    intro x; exact Subsingleton.elim x 1 ▸ ((⊥ : Subgroup (GL (Fin 0) K)).subgroupOf H).one_mem

/-- Base case of `JordanIndHyp` at dimension `1` with `M = 2`, `N = 1`. -/
theorem jordanIndHyp_one.{u} : JordanIndHyp.{u} 1 2 1 := by
  refine ⟨le_rfl, le_rfl, fun K _ H _ _ ↦ ?_⟩; have hMF : IsMFan 2 H := by
    refine ⟨le_rfl, 1, fun f _ ↦ ?_, fun i j ↦ Or.inl ?_⟩
    · have h00 : (f : Matrix (Fin 1) (Fin 1) K) 0 0 ≠ 0 := by
        simpa [Matrix.det_fin_one] using (Matrix.GeneralLinearGroup.det f).ne_zero
      refine ⟨fun _ ↦ Units.mk0 _ h00, Units.ext ?_⟩
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
    · rw [Subsingleton.elim i j]; exact ratioSet_self _ _
  refine ⟨H, ⟨le_rfl, hMF, fun F' hF' _ hHF' ↦ le_antisymm hHF' hF'⟩, ?_, by simp⟩
  exact fun F' ⟨hF'H, _, hmax'⟩ ↦ hmax' H le_rfl hMF hF'H

/-- Maximum fan parameter `max_{0 < r < n} (M_prev r ⊔ M_prev (n - r))` from smaller dimensions. -/
@[expose] def jordanStepRed (M_prev : ℕ → ℕ) (n : ℕ) : ℕ :=
  Finset.sup (Finset.Ioo 0 n) (fun r ↦ M_prev r ⊔ M_prev (n - r))

/-- Repaired centralizer abelian-subgroup index bound `max_{0 < r < n} N_prev r * N_prev (n - r)`
from smaller dimensions. -/
@[expose] def jordanStepNCent (N_prev : ℕ → ℕ) (n : ℕ) : ℕ :=
  Finset.sup (Finset.Ioo 0 n) (fun r ↦ N_prev r * N_prev (n - r))

/-- Inductive step threshold on `M` at dimension `n`, ensuring `2 ≤ M`,
`M ≥ max (M_prev r) (M_prev (n - r))` for all `0 < r < n`, and `M > jordanStepNCent N_prev n`. -/
@[expose] def jordanStepM (M_prev N_prev : ℕ → ℕ) (n : ℕ) : ℕ :=
  max 2 (max (jordanStepRed M_prev n) (jordanStepNCent N_prev n + 1))

/-- Explicit index bound `N₀(n, M) = jordanStepNCent N_prev n * (M - 1) ^ (n - 1)` for
`[C_G(g) : F_g]` when `g ∈ G` is non-scalar. -/
@[expose] def jordanStepFanIndex (N_prev : ℕ → ℕ) (n M : ℕ) : ℕ :=
  jordanStepNCent N_prev n * (M - 1) ^ (n - 1)

/-- Each product `N_prev r * N_prev (n - r)` (`0 < r < n`) is bounded by `jordanStepNCent`. -/
theorem le_jordanStepNCent {N_prev : ℕ → ℕ} {n r : ℕ} (hr0 : 0 < r) (hrn : r < n) :
    N_prev r * N_prev (n - r) ≤ jordanStepNCent N_prev n :=
  Finset.le_sup (f := fun k ↦ N_prev k * N_prev (n - k)) (Finset.mem_Ioo.mpr ⟨hr0, hrn⟩)

/-- Positivity of `jordanStepNCent` for `2 ≤ n` when `1 ≤ N_prev r` below `n`. -/
theorem one_le_jordanStepNCent {N_prev : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hN : ∀ r, 0 < r → r < n → 1 ≤ N_prev r) : 1 ≤ jordanStepNCent N_prev n :=
  (Nat.mul_le_mul (hN 1 (by omega) (by omega)) (hN (n - 1) (by omega) (by omega))).trans
    (le_jordanStepNCent (by omega) (by omega))

/-- Any `M ≥ jordanStepM M_prev N_prev n` satisfies `2 ≤ M`. -/
theorem two_le_of_jordanStepM_le {M_prev N_prev : ℕ → ℕ} {n M : ℕ}
    (hM : jordanStepM M_prev N_prev n ≤ M) : 2 ≤ M :=
  (le_max_left 2 _).trans hM

/-- Any `M ≥ jordanStepM M_prev N_prev n` strictly exceeds `jordanStepNCent N_prev n`. -/
theorem jordanStepNCent_lt_of_jordanStepM_le {M_prev N_prev : ℕ → ℕ} {n M : ℕ}
    (hM : jordanStepM M_prev N_prev n ≤ M) : jordanStepNCent N_prev n < M := by
  have h1 : jordanStepNCent N_prev n + 1 ≤ M :=
    ((le_max_right _ _).trans (le_max_right 2 _)).trans hM
  omega

/-- Positivity of `jordanStepFanIndex` for `2 ≤ n` and `2 ≤ M`. -/
theorem one_le_jordanStepFanIndex {N_prev : ℕ → ℕ} {n M : ℕ} (hn : 2 ≤ n) (hM : 2 ≤ M)
    (hN : ∀ r, 0 < r → r < n → 1 ≤ N_prev r) : 1 ≤ jordanStepFanIndex N_prev n M :=
  Nat.mul_le_mul (one_le_jordanStepNCent hn hN) (Nat.one_le_pow _ _ (by omega))

end InductionSetup

/-! ### 2. Finite subgroup helpers and reducible decomposition step -/

section ReducibleStep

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

private lemma le_inf_centralizer_singleton {n : ℕ} {K : Type*} [Field K]
    {F G : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K} (hFG : F ≤ G)
    (hcomm : ∀ x ∈ F, x * g = g * x) :
    F ≤ G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K)) :=
  le_inf hFG fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, hcomm x hx]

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

/-- If `ℱ` is the unique maximal `M`-fan of a finite subgroup `H ≤ GL (Fin n) K`, then `ℱ` is
normal in `H`. -/
theorem IsMaximalMFan.normal_of_unique {n M : ℕ} {K : Type*} [Field K]
    {H ℱ : Subgroup (GL (Fin n) K)} (hmax : IsMaximalMFan M H ℱ)
    (huniq : ∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M H F' → F' = ℱ) :
    H ≤ Subgroup.normalizer ℱ := by
  intro h hh; obtain ⟨hℱH, hMℱ, hmaxim⟩ := hmax; have heq := huniq (conjSubgroup h ℱ)
    ⟨by rw [← conjSubgroup_eq_self_of_mem hh]; exact conjSubgroup_mono h hℱH,
      hMℱ.conj h, fun F' hF'H hMF' hle ↦ by
        have hpre := hmaxim (conjSubgroup h⁻¹ F')
          (by rw [← conjSubgroup_eq_self_of_mem (H.inv_mem hh)]; exact conjSubgroup_mono h⁻¹ hF'H)
          (hMF'.conj h⁻¹)
          ((conjSubgroup_inv_conjSubgroup h ℱ).symm.trans_le (conjSubgroup_mono h⁻¹ hle))
        rw [hpre, conjSubgroup_conjSubgroup_inv]⟩
  rw [Subgroup.mem_normalizer_iff]; intro x
  have h1 : h * x * h⁻¹ ∈ conjSubgroup h ℱ ↔ h * x * h⁻¹ ∈ ℱ := by rw [heq]
  rw [mem_conjSubgroup_iff] at h1; have hx : h⁻¹ * (h * x * h⁻¹) * h = x := by group
  rwa [hx] at h1

/-- If a finite subgroup `H ≤ GL (Fin n) K` of diagonalizable elements embeds into
`GL (Fin r) K × GL (Fin (n - r)) K` via diagonalizability-preserving homomorphisms and
`JordanIndHyp` holds at `r` and `n - r`, then `H` admits a normal abelian subgroup `A ≤ H` of
index `A.relIndex H ≤ N_r * N_nr`. -/
theorem exists_normal_abelian_of_block_proj.{u} {n r M_r N_r M_nr N_nr : ℕ}
    {K : Type u} [Field K] (H : Subgroup (GL (Fin n) K)) [Finite H]
    (projLeft : H →* GL (Fin r) K) (projRight : H →* GL (Fin (n - r)) K)
    (hinj : Function.Injective (projLeft.prod projRight))
    (hdiag_proj : ∀ h : H, (projLeft h : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
        (projRight h : Matrix (Fin (n - r)) (Fin (n - r)) K).IsDiagonalizable)
    (hIH_r : JordanIndHyp.{u} r M_r N_r) (hIH_nr : JordanIndHyp.{u} (n - r) M_nr N_nr) :
    ∃ A : Subgroup (GL (Fin n) K),
      A ≤ H ∧ IsMulCommutative A ∧ H ≤ Subgroup.normalizer A ∧ A.relIndex H ≤ N_r * N_nr := by
  let H₁ : Subgroup (GL (Fin r) K) := (⊤ : Subgroup H).map projLeft
  let H₂ : Subgroup (GL (Fin (n - r)) K) := (⊤ : Subgroup H).map projRight
  have hH₁_fin : Finite H₁ := Finite.of_surjective
    (fun h : H ↦ (⟨projLeft h, Subgroup.mem_map.mpr ⟨h, trivial, rfl⟩⟩ : H₁))
    (by rintro ⟨_, h, _, rfl⟩; exact ⟨h, rfl⟩)
  have hH₂_fin : Finite H₂ := Finite.of_surjective
    (fun h : H ↦ (⟨projRight h, Subgroup.mem_map.mpr ⟨h, trivial, rfl⟩⟩ : H₂))
    (by rintro ⟨_, h, _, rfl⟩; exact ⟨h, rfl⟩)
  obtain ⟨_, _, hIH1⟩ := hIH_r; obtain ⟨_, _, hIH2⟩ := hIH_nr
  obtain ⟨ℱ₁, hmax1, huniq1, hidx1⟩ := hIH1 K H₁ (by rintro _ ⟨h, _, rfl⟩; exact (hdiag_proj h).1)
  obtain ⟨ℱ₂, hmax2, huniq2, hidx2⟩ := hIH2 K H₂ (by rintro _ ⟨h, _, rfl⟩; exact (hdiag_proj h).2)
  have hℱ₁_norm := hmax1.normal_of_unique huniq1; have hℱ₂_norm := hmax2.normal_of_unique huniq2
  let A_sub : Subgroup H := ℱ₁.comap projLeft ⊓ ℱ₂.comap projRight
  let A : Subgroup (GL (Fin n) K) := A_sub.map H.subtype
  refine ⟨A, by rintro _ ⟨h, _, rfl⟩; exact h.2, ⟨⟨fun x y ↦ Subtype.ext ?_⟩⟩, ?_, ?_⟩
  · obtain ⟨hx, hxA, hxeq⟩ := x.2; obtain ⟨hy, hyA, hyeq⟩ := y.2
    have hcomm_H : hx * hy = hy * hx := hinj (Prod.ext
      (by simpa [map_mul] using fan_comm_val hmax1.2.1 hxA.1 hyA.1)
      (by simpa [map_mul] using fan_comm_val hmax2.2.1 hxA.2 hyA.2))
    change x.1 * y.1 = y.1 * x.1; rw [← hxeq, ← hyeq]; exact congrArg Subtype.val hcomm_H
  · intro g hg; rw [Subgroup.mem_normalizer_iff]; intro x; let g' : H := ⟨g, hg⟩
    have hg1 : projLeft g' ∈ H₁ := Subgroup.mem_map.mpr ⟨g', trivial, rfl⟩
    have hg2 : projRight g' ∈ H₂ := Subgroup.mem_map.mpr ⟨g', trivial, rfl⟩
    simp only [A, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right, A_sub, Subgroup.mem_inf, Subgroup.mem_comap]
    have hconj_p : ∀ (x : GL (Fin n) K) (hxH : x ∈ H) (hcH : g * x * g⁻¹ ∈ H),
        projLeft ⟨g * x * g⁻¹, hcH⟩ = projLeft g' * projLeft ⟨x, hxH⟩ * (projLeft g')⁻¹ ∧
        projRight ⟨g * x * g⁻¹, hcH⟩ = projRight g' * projRight ⟨x, hxH⟩ * (projRight g')⁻¹ := by
      intro x hxH hcH
      have heq : (⟨g * x * g⁻¹, hcH⟩ : H) = g' * ⟨x, hxH⟩ * g'⁻¹ := Subtype.ext rfl
      exact ⟨by rw [heq, map_mul, map_mul, map_inv], by rw [heq, map_mul, map_mul, map_inv]⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hxH, hx1, hx2⟩; have hcH := H.mul_mem (H.mul_mem hg hxH) (H.inv_mem hg)
      obtain ⟨hp1, hp2⟩ := hconj_p x hxH hcH
      exact ⟨hcH, by rw [hp1]; exact (Subgroup.mem_normalizer_iff.mp (hℱ₁_norm hg1) _).mp hx1,
        by rw [hp2]; exact (Subgroup.mem_normalizer_iff.mp (hℱ₂_norm hg2) _).mp hx2⟩
    · rintro ⟨hcH, hx1, hx2⟩; have hxH := (conj_mem_group_iff hg x).mp hcH
      obtain ⟨hp1, hp2⟩ := hconj_p x hxH hcH; rw [hp1] at hx1; rw [hp2] at hx2
      exact ⟨hxH, (Subgroup.mem_normalizer_iff.mp (hℱ₁_norm hg1) _).mpr hx1,
        (Subgroup.mem_normalizer_iff.mp (hℱ₂_norm hg2) _).mpr hx2⟩
  · calc A.relIndex H = (ℱ₁.comap projLeft ⊓ ℱ₂.comap projRight).index := by
          rw [Subgroup.relIndex, Subgroup.subgroupOf,
            Subgroup.comap_map_eq_self_of_injective H.subtype_injective A_sub]
      _ ≤ (ℱ₁.comap projLeft).index * (ℱ₂.comap projRight).index := Subgroup.index_inf_le
      _ = ℱ₁.relIndex H₁ * ℱ₂.relIndex H₂ := by
          rw [Subgroup.index_comap, MonoidHom.range_eq_map,
            Subgroup.index_comap, MonoidHom.range_eq_map]
      _ ≤ N_r * N_nr := Nat.mul_le_mul hidx1 hidx2

/-- Reducible decomposition step (Section 3, lines 285–287): if `H ≤ GL (Fin n) K` embeds into
`GL (Fin r) K × GL (Fin (n - r)) K` preserving diagonalizability, `JordanIndHyp` holds at `r` and
`n - r`, `2 ≤ M`, and `N_r * N_nr < M`, then `H` admits a unique maximal `M`-fan `ℱ ≤ H` with
`ℱ.relIndex H ≤ (N_r * N_nr) * (M - 1) ^ (n - 1)`. -/
theorem reducible_unique_maximal_mfan_of_block_proj.{u} {n r M_r N_r M_nr N_nr M : ℕ}
    {K : Type u} [Field K] (H : Subgroup (GL (Fin n) K)) [Finite H]
    (hdiag : ∀ h ∈ H, (h : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (projLeft : H →* GL (Fin r) K) (projRight : H →* GL (Fin (n - r)) K)
    (hinj : Function.Injective (projLeft.prod projRight))
    (hdiag_proj : ∀ h : H, (projLeft h : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
        (projRight h : Matrix (Fin (n - r)) (Fin (n - r)) K).IsDiagonalizable)
    (hIH_r : JordanIndHyp.{u} r M_r N_r) (hIH_nr : JordanIndHyp.{u} (n - r) M_nr N_nr)
    (hM2 : 2 ≤ M) (hJM : N_r * N_nr < M) :
    let ℱ := sSup {F : Subgroup (GL (Fin n) K) | F ≤ H ∧ IsMFan M F}
    IsMaximalMFan M H ℱ ∧ (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M H F' → F' = ℱ) ∧
      ℱ.relIndex H ≤ (N_r * N_nr) * (M - 1) ^ (n - 1) := by
  obtain ⟨A, hAH, _, hAnorm, hAidx⟩ :=
    exists_normal_abelian_of_block_proj H projLeft projRight hinj hdiag_proj hIH_r hIH_nr
  obtain ⟨_, _, _, _, hmax, huniq, _, hidx⟩ :=
    equivalence_main1_to_main2 H A hdiag hAH hAnorm hAidx hM2 hJM
  exact ⟨hmax, huniq, hidx⟩

/-- Geometric reducible decomposition step (lines 285–287): if `H ≤ GL (Fin n) K` stabilizes a
nontrivial direct sum decomposition `V₁ ⊕ V₂ = ⊤` (`IsCompl V₁ V₂`, `Module.finrank K V₁ = r`,
`Module.finrank K V₂ = n - r` with `0 < r < n`) and `JordanIndHyp` holds below `n`, then for every
`M ≥ jordanStepM M_prev N_prev n`, `H` admits a unique maximal `M`-fan `ℱ ≤ H` with
`ℱ.relIndex H ≤ jordanStepFanIndex N_prev n M`. -/
theorem reducible_unique_maximal_mfan.{u} {n r M : ℕ} {K : Type u} [Field K]
    (H : Subgroup (GL (Fin n) K)) [Finite H]
    (hdiag : ∀ h ∈ H, (h : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    (V₁ V₂ : Submodule K (Fin n → K)) (hcompl : IsCompl V₁ V₂)
    (hr0 : 0 < r) (hrn : r < n)
    (hr_dim : Module.finrank K V₁ = r) (hnr_dim : Module.finrank K V₂ = n - r)
    (hstab₁ : ∀ h ∈ H, ∀ v ∈ V₁, (h : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ V₁)
    (hstab₂ : ∀ h ∈ H, ∀ v ∈ V₂, (h : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ V₂)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ m, 0 < m → m < n → JordanIndHyp.{u} m (M_prev m) (N_prev m))
    (hM : jordanStepM M_prev N_prev n ≤ M) :
    let ℱ := sSup {F : Subgroup (GL (Fin n) K) | F ≤ H ∧ IsMFan M F}
    IsMaximalMFan M H ℱ ∧ (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M H F' → F' = ℱ) ∧
      ℱ.relIndex H ≤ jordanStepFanIndex N_prev n M := by
  let b₁ := Module.finBasisOfFinrankEq K V₁ hr_dim
  let b₂ := Module.finBasisOfFinrankEq K V₂ hnr_dim
  let v : Fin r ⊕ Fin (n - r) → (Fin n → K) :=
    Sum.elim (fun i ↦ (b₁ i : Fin n → K)) (fun j ↦ (b₂ j : Fin n → K))
  have hv_lin : LinearIndependent K v := LinearIndependent.sum_type
    (b₁.linearIndependent.map' V₁.subtype (Submodule.ker_subtype V₁))
    (b₂.linearIndependent.map' V₂.subtype (Submodule.ker_subtype V₂))
    (Disjoint.mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b₁ i).2))
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b₂ j).2)) hcompl.disjoint)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    have hmem : ∀ {m : ℕ} {W : Submodule K (Fin n → K)} (bW : Module.Basis (Fin m) K W)
        (injW : Fin m → Fin r ⊕ Fin (n - r)),
        (∀ k, v (injW k) = (bW k : Fin n → K)) → W ≤ Submodule.span K (Set.range v) := by
      intro m W bW injW hvw x hx
      have h2 : x ∈ (Submodule.span K (Set.range bW)).map W.subtype :=
        Submodule.mem_map.mpr ⟨⟨x, hx⟩, by rw [bW.span_eq]; trivial, rfl⟩
      rw [Submodule.map_span] at h2; exact Submodule.span_mono
        (by rintro _ ⟨⟨w, _⟩, ⟨k, hk⟩, rfl⟩; exact ⟨injW k, by simp [hvw k, ← hk]⟩) h2
    rw [← hcompl.sup_eq_top]
    exact sup_le (hmem b₁ Sum.inl fun _ ↦ rfl) (hmem b₂ Sum.inr fun _ ↦ rfl)
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
  let b : Module.Basis (Fin n) K (Fin n → K) := (Module.Basis.mk hv_lin hv_span).reindex e
  let P₀ : GL (Fin n) K := Units.mkOfMulEqOne ((Pi.basisFun K (Fin n)).toMatrix b)
    (b.toMatrix (Pi.basisFun K (Fin n))) (Module.Basis.toMatrix_mul_toMatrix_flip _ b)
  have hP₀_mulVec : ∀ k : Fin n, (P₀ : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single k 1 = b k :=
    fun k ↦ by ext p; simp [P₀, Matrix.mulVec_single, Module.Basis.toMatrix_apply]
  have hP₀_inv_mulVec : ∀ k : Fin n, (↑P₀⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ b k = Pi.single k 1 :=
    fun k ↦ by rw [← hP₀_mulVec k, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec]
  let φ := Units.mapEquiv (Matrix.reindexAlgEquiv K K e.symm).toMulEquiv
  have hoff_block : ∀ {m₁ m₂ : ℕ} {W₁ : Submodule K (Fin n → K)} (bW₁ : Module.Basis (Fin m₁) K W₁)
      (inj₁ : Fin m₁ → Fin r ⊕ Fin (n - r)) (inj₂ : Fin m₂ → Fin r ⊕ Fin (n - r)),
      (∀ k, v (inj₁ k) = (bW₁ k : Fin n → K)) → (∀ k₁ k₂, inj₁ k₁ ≠ inj₂ k₂) →
      (∀ h ∈ H, ∀ w ∈ W₁, (h : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W₁) →
      ∀ (h : H) (k₂ : Fin m₂) (k₁ : Fin m₁),
        ((P₀⁻¹ * h.1 * P₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          (e (inj₂ k₂)) (e (inj₁ k₁)) = 0 := by
    intro m₁ m₂ W₁ bW₁ inj₁ inj₂ hvw₁ hdisj hstabW h k₂ k₁
    have hb : ∀ k', b (e (inj₁ k')) = (bW₁ k' : Fin n → K) :=
      fun k' ↦ by simp [b, Module.Basis.reindex_apply, Module.Basis.mk_apply, hvw₁]
    let w : W₁ := ⟨(h.1 : Matrix (Fin n) (Fin n) K) *ᵥ b (e (inj₁ k₁)),
      hb k₁ ▸ hstabW h.1 h.2 (bW₁ k₁ : Fin n → K) (bW₁ k₁).2⟩
    have hw_sum : (w : Fin n → K) = ∑ k' : Fin m₁, bW₁.repr w k' • b (e (inj₁ k')) :=
      (congrArg Subtype.val (bW₁.sum_repr w).symm).trans
        (by rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by simp [hb k'])
    have hcol : ((P₀⁻¹ * h.1 * P₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
        Pi.single (e (inj₁ k₁)) 1 = ∑ k' : Fin m₁, bW₁.repr w k' • Pi.single (e (inj₁ k')) 1 := by
      calc ((P₀⁻¹ * h.1 * P₀ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ
              Pi.single (e (inj₁ k₁)) 1
          = (↑P₀⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ (w : Fin n → K) := by
            rw [Units.val_mul, ← Matrix.mulVec_mulVec, hP₀_mulVec,
              Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = ∑ k' : Fin m₁, bW₁.repr w k' • Pi.single (e (inj₁ k')) 1 := by
            rw [hw_sum, Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun k' _ ↦ by rw [Matrix.mulVec_smul, hP₀_inv_mulVec]
    have hentry := congrFun hcol (e (inj₂ k₂))
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, Finset.sum_apply] at hentry
    rw [hentry]; refine Finset.sum_eq_zero fun k' _ ↦ ?_
    have hne : e (inj₂ k₂) ≠ e (inj₁ k') := fun hEq ↦ hdisj k' k₂ (e.injective hEq).symm
    simp [Pi.single_eq_of_ne hne 1]
  have hmat_blk : ∀ h : H, ((φ (P₀⁻¹ * h.1 * P₀) : GL (Fin r ⊕ Fin (n - r)) K) :
        Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K) =
      Matrix.fromBlocks (((φ (P₀⁻¹ * h.1 * P₀) : GL (Fin r ⊕ Fin (n - r)) K) :
          Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix Sum.inl Sum.inl) 0 0
        (((φ (P₀⁻¹ * h.1 * P₀) : GL (Fin r ⊕ Fin (n - r)) K) :
          Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix Sum.inr Sum.inr) := by
    intro h; ext (a | c) (a' | c')
    exacts [rfl,
      hoff_block b₂ Sum.inr Sum.inl (fun _ ↦ rfl) (fun _ _ ↦ Sum.inr_ne_inl) hstab₂ h a c',
      hoff_block b₁ Sum.inl Sum.inr (fun _ ↦ rfl) (fun _ _ ↦ Sum.inl_ne_inr) hstab₁ h c a', rfl]
  have hblk_ex : ∀ h : H, ∃ (A : GL (Fin r) K) (B : GL (Fin (n - r)) K),
      φ (P₀⁻¹ * h.1 * P₀) = Units.mkOfMulEqOne (Matrix.fromBlocks (A : Matrix (Fin r) (Fin r) K) 0 0
          (B : Matrix (Fin (n - r)) (Fin (n - r)) K))
        (Matrix.fromBlocks (↑A⁻¹ : Matrix (Fin r) (Fin r) K) 0 0
          (↑B⁻¹ : Matrix (Fin (n - r)) (Fin (n - r)) K))
        (by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]) := by
    intro h; let X : GL (Fin r ⊕ Fin (n - r)) K := φ (P₀⁻¹ * h.1 * P₀)
    have hX_inv : X⁻¹ = φ (P₀⁻¹ * (h⁻¹).1 * P₀) := by
      rw [← map_inv]; congr 1; change (P₀⁻¹ * h.1 * P₀)⁻¹ = P₀⁻¹ * h.1⁻¹ * P₀; group
    let A_val := (X : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix
      Sum.inl Sum.inl
    let A_inv := (↑X⁻¹ : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix
      Sum.inl Sum.inl
    let B_val := (X : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix
      Sum.inr Sum.inr
    let B_inv := (↑X⁻¹ : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).submatrix
      Sum.inr Sum.inr
    have hMX : (X : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K) =
        Matrix.fromBlocks A_val 0 0 B_val := hmat_blk h
    have hNX : (↑X⁻¹ : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K) =
        Matrix.fromBlocks A_inv 0 0 B_inv := by
      simpa only [X, A_inv, B_inv, hX_inv] using hmat_blk h⁻¹
    have hMN := Units.mul_inv X; have hNM := Units.inv_mul X
    rw [hMX, hNX, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hMN hNM
    refine ⟨⟨A_val, A_inv, ?_, ?_⟩, ⟨B_val, B_inv, ?_, ?_⟩, Units.ext hMX⟩
    · ext i j
      simpa only [Matrix.fromBlocks_apply₁₁, Matrix.zero_mul, add_zero] using
        congrFun (congrFun hMN (Sum.inl i)) (Sum.inl j)
    · ext i j
      simpa only [Matrix.fromBlocks_apply₁₁, Matrix.zero_mul, add_zero] using
        congrFun (congrFun hNM (Sum.inl i)) (Sum.inl j)
    · ext i j
      simpa only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add] using
        congrFun (congrFun hMN (Sum.inr i)) (Sum.inr j)
    · ext i j
      simpa only [Matrix.fromBlocks_apply₂₂, Matrix.zero_mul, zero_add] using
        congrFun (congrFun hNM (Sum.inr i)) (Sum.inr j)
  classical
  choose uA uB huAB using hblk_ex
  have hinj_blk : ∀ {A₁ A₂ : GL (Fin r) K} {B₁ B₂ : GL (Fin (n - r)) K},
      Matrix.fromBlocks (A₁ : Matrix (Fin r) (Fin r) K) 0 0
        (B₁ : Matrix (Fin (n - r)) (Fin (n - r)) K) =
      Matrix.fromBlocks (A₂ : Matrix (Fin r) (Fin r) K) 0 0
        (B₂ : Matrix (Fin (n - r)) (Fin (n - r)) K) →
      A₁ = A₂ ∧ B₁ = B₂ := fun hmat ↦
    ⟨by ext i j; exact congrFun (congrFun (congrArg (·.submatrix Sum.inl Sum.inl) hmat) i) j,
     by ext i j; exact congrFun (congrFun (congrArg (·.submatrix Sum.inr Sum.inr) hmat) i) j⟩
  have hone_blk : uA 1 = 1 ∧ uB 1 = 1 := by
    have h1 := congrArg Units.val (huAB 1)
    simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel, map_one, Units.val_one,
      Units.val_mkOfMulEqOne, ← Matrix.fromBlocks_one] at h1
    exact hinj_blk h1.symm
  have hmul_blk : ∀ h₁ h₂ : H, uA (h₁ * h₂) = uA h₁ * uA h₂ ∧ uB (h₁ * h₂) = uB h₁ * uB h₂ := by
    intro h₁ h₂
    have hconj : P₀⁻¹ * (h₁ * h₂).1 * P₀ = (P₀⁻¹ * h₁.1 * P₀) * (P₀⁻¹ * h₂.1 * P₀) := by
      change P₀⁻¹ * (h₁.1 * h₂.1) * P₀ = (P₀⁻¹ * h₁.1 * P₀) * (P₀⁻¹ * h₂.1 * P₀); group
    have hm := congrArg Units.val (huAB (h₁ * h₂))
    have hm' : ((φ (P₀⁻¹ * (h₁ * h₂).1 * P₀) : GL (Fin r ⊕ Fin (n - r)) K) :
        Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K) =
      Matrix.fromBlocks ((uA h₁ * uA h₂ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) 0 0
        ((uB h₁ * uB h₂ : GL (Fin (n - r)) K) : Matrix (Fin (n - r)) (Fin (n - r)) K) := by
      rw [hconj, map_mul, Units.val_mul, congrArg Units.val (huAB h₁), congrArg Units.val (huAB h₂)]
      simp [Matrix.fromBlocks_multiply, Units.val_mul]
    rw [hm, Units.val_mkOfMulEqOne] at hm'; exact hinj_blk hm'
  let projLeft : H →* GL (Fin r) K :=
    { toFun := uA, map_one' := hone_blk.1, map_mul' := fun h₁ h₂ ↦ (hmul_blk h₁ h₂).1 }
  let projRight : H →* GL (Fin (n - r)) K :=
    { toFun := uB, map_one' := hone_blk.2, map_mul' := fun h₁ h₂ ↦ (hmul_blk h₁ h₂).2 }
  have hinj : Function.Injective (projLeft.prod projRight) := fun h₁ h₂ hprod ↦ by
    have hu1 : uA h₁ = uA h₂ := congrArg Prod.fst hprod
    have hu2 : uB h₁ = uB h₂ := congrArg Prod.snd hprod
    have hconj : P₀⁻¹ * h₁.1 * P₀ = P₀⁻¹ * h₂.1 * P₀ :=
      φ.injective (by rw [huAB h₁, huAB h₂, hu1, hu2])
    ext1; calc h₁.1 = P₀ * (P₀⁻¹ * h₁.1 * P₀) * P₀⁻¹ := by group
      _ = P₀ * (P₀⁻¹ * h₂.1 * P₀) * P₀⁻¹ := by rw [hconj]
      _ = h₂.1 := by group
  have hdiag_proj : ∀ h : H, (projLeft h : Matrix (Fin r) (Fin r) K).IsDiagonalizable ∧
        (projRight h : Matrix (Fin (n - r)) (Fin (n - r)) K).IsDiagonalizable := fun h ↦ by
    have hd := (Matrix.isDiagonalizable_submatrix_equiv_iff _ e).mpr
      ((Matrix.isDiagonalizable_conj_iff (h.1 : Matrix (Fin n) (Fin n) K) P₀).mpr (hdiag h.1 h.2))
    change ((φ (P₀⁻¹ * h.1 * P₀) : GL (Fin r ⊕ Fin (n - r)) K) :
      Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) K).IsDiagonalizable at hd
    rwa [huAB h, Units.val_mkOfMulEqOne, Matrix.isDiagonalizable_fromBlocks_zero_iff] at hd
  obtain ⟨hmax, huniq, hidx⟩ := reducible_unique_maximal_mfan_of_block_proj H hdiag
    projLeft projRight hinj hdiag_proj (hIH r hr0 hrn) (hIH (n - r) (by omega) (by omega))
    (two_le_of_jordanStepM_le hM)
    ((le_jordanStepNCent hr0 hrn).trans_lt (jordanStepNCent_lt_of_jordanStepM_le hM))
  exact ⟨hmax, huniq, hidx.trans (Nat.mul_le_mul_right _ (le_jordanStepNCent hr0 hrn))⟩

end ReducibleStep

/-! ### 3. Associated $M$-fan $F_g$ of non-scalar elements (Lemma `\ref{max}`) -/

section AssociatedFanDefs

variable {n : ℕ} {K : Type*} [Field K]

/-- The `M`-fan `F_g` associated with `g ∈ G`: the subgroup generated by all `M`-fans in
`C_G(g) = G ⊓ Subgroup.centralizer {g}`. When `g ∈ G \ scalarSubgroup G` and the induction
hypothesis holds below dimension `n`, `F_g` is the unique maximal `M`-fan of `C_G(g)`. -/
@[expose] def associatedFan (M : ℕ) (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) :
    Subgroup (GL (Fin n) K) :=
  sSup {F : Subgroup (GL (Fin n) K) |
    F ≤ G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K)) ∧ IsMFan M F}

/-- An element `g ∈ G` is associated with an `M`-fan `F` in `G` if `F` lies in and is the
unique maximal `M`-fan of `C_G(g) = G ⊓ Subgroup.centralizer {g}`. -/
@[expose] def IsAssociatedWith (M : ℕ) (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K)
    (F : Subgroup (GL (Fin n) K)) : Prop :=
  g ∈ G ∧
    IsMaximalMFan M (G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K))) F ∧
    ∀ F' : Subgroup (GL (Fin n) K),
      IsMaximalMFan M (G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K))) F' → F' = F

/-- If `g` is associated with `F` in `G`, then `g ∈ G`. -/
theorem IsAssociatedWith.mem_group {M : ℕ} {G : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K}
    {F : Subgroup (GL (Fin n) K)} (h : IsAssociatedWith M G g F) : g ∈ G :=
  h.1

/-- If `g` is associated with `F` in `G`, then `F` is a maximal `M`-fan of `C_G(g)`. -/
theorem IsAssociatedWith.isMaximalMFan {M : ℕ} {G : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K}
    {F : Subgroup (GL (Fin n) K)} (h : IsAssociatedWith M G g F) :
    IsMaximalMFan M (G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K))) F :=
  h.2.1

/-- If `g` is associated with `F` in `G`, then `F` is the unique maximal `M`-fan of `C_G(g)`. -/
theorem IsAssociatedWith.unique {M : ℕ} {G : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K}
    {F : Subgroup (GL (Fin n) K)} (h : IsAssociatedWith M G g F) :
    ∀ F' : Subgroup (GL (Fin n) K),
      IsMaximalMFan M (G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K))) F' → F' = F :=
  h.2.2

/-- Conjugation equivariance of `associatedFan`: for `h ∈ G`, `F_{h g h⁻¹} = h F_g h⁻¹`. -/
theorem associatedFan_conj (M : ℕ) {G : Subgroup (GL (Fin n) K)} {h : GL (Fin n) K}
    (hh : h ∈ G) (g : GL (Fin n) K) :
    associatedFan M G (h * g * h⁻¹) = conjSubgroup h (associatedFan M G g) := by
  have hle : ∀ {u : GL (Fin n) K}, u ∈ G → ∀ y : GL (Fin n) K,
      associatedFan M G (u * y * u⁻¹) ≤ conjSubgroup u (associatedFan M G y) := by
    intro u hu y
    have hu_cent : conjSubgroup u (Subgroup.centralizer ({y} : Set (GL (Fin n) K))) =
        Subgroup.centralizer ({u * y * u⁻¹} : Set (GL (Fin n) K)) := by
      ext x; simp only [mem_conjSubgroup_iff, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq]
      refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
      · calc (u * y * u⁻¹) * x = u * (y * (u⁻¹ * x * u)) * u⁻¹ := by group
          _ = x * (u * y * u⁻¹) := by rw [hc]; group
      · calc y * (u⁻¹ * x * u) = u⁻¹ * ((u * y * u⁻¹) * x) * u := by group
          _ = (u⁻¹ * x * u) * y := by rw [hc]; group
    refine sSup_le fun F ⟨hFC, hMF⟩ ↦ ?_
    have hFC' : conjSubgroup u⁻¹ F ≤ G ⊓ Subgroup.centralizer ({y} : Set (GL (Fin n) K)) :=
      (conjSubgroup_mono u⁻¹ hFC).trans (by rw [conjSubgroup_inf,
        conjSubgroup_eq_self_of_mem (G.inv_mem hu), ← hu_cent, conjSubgroup_inv_conjSubgroup])
    exact (conjSubgroup_conjSubgroup_inv u F).symm.trans_le
      (conjSubgroup_mono u (le_sSup ⟨hFC', hMF.conj u⁻¹⟩))
  refine le_antisymm (hle hh g) ?_
  simpa [mul_assoc] using conjSubgroup_mono h (hle (G.inv_mem hh) (h * g * h⁻¹))

/-- Scalar matrices in `G` commute with every element and hence lie in `associatedFan M G g`
whenever `2 ≤ M`. -/
theorem scalarSubgroup_le_associatedFan {M : ℕ} (hM : 2 ≤ M)
    (G : Subgroup (GL (Fin n) K)) (g : GL (Fin n) K) : scalarSubgroup G ≤ associatedFan M G g :=
  le_sSup ⟨le_inf inf_le_right fun _ hs ↦ Subgroup.mem_centralizer_iff.mpr fun _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hs) g,
    isMFan_scalarSubgroup hM G⟩

end AssociatedFanDefs

/-- Lemma `\ref{max}` and Eq. `\eqref{borne}` (lines 289–302): if `g ∈ G` is not a scalar
matrix, then `C_G(g) = G ⊓ Subgroup.centralizer {g}` contains a unique maximal `M`-fan
`associatedFan M G g`, which contains `scalarSubgroup G` and has index at most
`jordanStepFanIndex N_prev n M` in `C_G(g)`. -/
theorem centralizer_unique_maximal_mfan.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M)
    {g : GL (Fin n) K} (hgG : g ∈ G) (hg_ns : g ∉ scalarSubgroup G) :
    let H := G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K)); let F_g := associatedFan M G g
    IsMaximalMFan M H F_g ∧ (∀ F' : Subgroup (GL (Fin n) K), IsMaximalMFan M H F' → F' = F_g) ∧
      (∀ F' : Subgroup (GL (Fin n) K), IsAssociatedWith M G g F' ↔ F' = F_g) ∧
      scalarSubgroup G ≤ F_g ∧ F_g.relIndex H ≤ jordanStepFanIndex N_prev n M := by
  intro H F_g; obtain ⟨r, ⟨hr0, hrn⟩, pL, pR, hinj_c, hdiag_c⟩ :=
    exists_block_decomposition_of_not_scalar (hdiag g hgG) (fun hrange ↦ hg_ns ⟨hrange, hgG⟩)
  let incl : H →* Subgroup.centralizer ({g} : Set (GL (Fin n) K)) := Subgroup.inclusion inf_le_right
  have hinj : Function.Injective ((pL.comp incl).prod (pR.comp incl)) := fun _ _ hxy ↦
    Subtype.ext (congrArg
      (fun z : Subgroup.centralizer ({g} : Set (GL (Fin n) K)) ↦ z.1) (hinj_c hxy))
  have hH_fin : Finite H := finite_of_le inf_le_left
  obtain ⟨hmax, huniq, hidx⟩ := reducible_unique_maximal_mfan_of_block_proj H
    (fun x hx ↦ hdiag x hx.1) (pL.comp incl) (pR.comp incl) hinj
    (fun x ↦ hdiag_c (incl x) (hdiag x.1 x.2.1))
    (hIH r hr0 hrn) (hIH (n - r) (by omega) (by omega))
    (two_le_of_jordanStepM_le hM)
    ((le_jordanStepNCent hr0 hrn).trans_lt (jordanStepNCent_lt_of_jordanStepM_le hM))
  refine ⟨hmax, huniq,
    fun F' ↦ ⟨fun hF' ↦ huniq F' hF'.isMaximalMFan, fun hF' ↦ hF' ▸ ⟨hgG, hmax, huniq⟩⟩,
    scalarSubgroup_le_associatedFan (two_le_of_jordanStepM_le hM) G g,
    hidx.trans (Nat.mul_le_mul_right _ (le_jordanStepNCent hr0 hrn))⟩

/-! ### 4. Unique maximal $M$-fan above a non-scalar fan (Lemma `\ref{max0}`) -/

section LemmaMax0

/-- Lemma `\ref{max0}` (lines 308–316): if `F ≤ G` is an `M`-fan not contained in
`scalarSubgroup G`, then `F` is contained in a unique maximal `M`-fan `ℱ` of `G`, and
`ℱ.relIndex (G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K))) ≤ jordanStepFanIndex N_prev n M`. -/
theorem unique_maximal_mfan_of_not_le_scalar.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M)
    {F : Subgroup (GL (Fin n) K)} (hFG : F ≤ G) (hMF : IsMFan M F)
    (hF_ns : ¬ F ≤ scalarSubgroup G) :
    ∃ ℱ : Subgroup (GL (Fin n) K), F ≤ ℱ ∧ IsMaximalMFan M G ℱ ∧
      (∀ ℱ' : Subgroup (GL (Fin n) K), IsMaximalMFan M G ℱ' → F ≤ ℱ' → ℱ' = ℱ) ∧
      IsMaximalMFan M (G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K))) ℱ ∧
      ℱ.relIndex (G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K))) ≤
        jordanStepFanIndex N_prev n M := by
  obtain ⟨f, hfF, hf_ns⟩ : ∃ f ∈ F, f ∉ scalarSubgroup G := by
    by_contra hall; push Not at hall; exact hF_ns hall
  let ℱ := associatedFan M G f; obtain ⟨hmax_cf, _, _, _, hidx_cf⟩ :=
    centralizer_unique_maximal_mfan G hdiag hIH hM (hFG hfF) hf_ns
  have hF_le_ℱ : F ≤ ℱ :=
    le_sSup ⟨le_inf_centralizer_singleton hFG fun x hx ↦ fan_comm_val hMF hx hfF, hMF⟩
  have hle_ℱ : ∀ F₁ ≤ G, IsMFan M F₁ → F ≤ F₁ → F₁ ≤ ℱ := fun F₁ hF₁G hMF₁ hFF₁ ↦
    le_sSup ⟨le_inf_centralizer_singleton hF₁G fun x hx ↦ fan_comm_val hMF₁ hx (hFF₁ hfF), hMF₁⟩
  have hℱ_le_G : ℱ ≤ G := hmax_cf.1.trans inf_le_left
  have hℱ_le_cF : ℱ ≤ G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K)) :=
    le_inf hℱ_le_G fun _ hx ↦ Subgroup.mem_centralizer_iff.mpr fun _ hy ↦
      fan_comm_val hmax_cf.2.1 (hF_le_ℱ hy) hx
  have hcF_le_cf : G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K)) ≤
      G ⊓ Subgroup.centralizer ({f} : Set (GL (Fin n) K)) :=
    inf_le_inf_left G (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hfF))
  have hcf_fin : Finite ↥(G ⊓ Subgroup.centralizer ({f} : Set (GL (Fin n) K))) :=
    finite_of_le inf_le_left
  exact ⟨ℱ, hF_le_ℱ, ⟨hℱ_le_G, hmax_cf.2.1, fun F₁ hF₁G hMF₁ hℱF₁ ↦
      le_antisymm hℱF₁ (hle_ℱ F₁ hF₁G hMF₁ (hF_le_ℱ.trans hℱF₁))⟩,
    fun ℱ' ⟨hℱ'G, hMℱ', hmaxim'⟩ hFℱ' ↦ hmaxim' ℱ hℱ_le_G hmax_cf.2.1 (hle_ℱ ℱ' hℱ'G hMℱ' hFℱ'),
    ⟨hℱ_le_cF, hmax_cf.2.1, fun F₁ hF₁cF hMF₁ hℱF₁ ↦
      hmax_cf.2.2 F₁ (hF₁cF.trans hcF_le_cf) hMF₁ hℱF₁⟩,
    (Subgroup.relIndex_le_of_le_right hcF_le_cf (Nat.pos_iff_ne_zero.mp
        (one_le_relIndex ℱ (G ⊓ Subgroup.centralizer ({f} : Set (GL (Fin n) K)))))).trans
      hidx_cf⟩

end LemmaMax0

/-! ### 5. Coset counting for intermediate and maximal fans (`\ref{enef}`, `\ref{maxfan}`) -/

section CountingLemmas

/-- The set of non-scalar elements `g ∈ G` whose associated `M`-fan is `F`. -/
@[expose] def associatedElements (M : ℕ) {n : ℕ} {K : Type*} [Field K]
    (G F : Subgroup (GL (Fin n) K)) : Set (GL (Fin n) K) :=
  {g ∈ G | g ∉ scalarSubgroup G ∧ associatedFan M G g = F}

/-- Membership characterization for `associatedElements`. -/
theorem mem_associatedElements_iff {M n : ℕ} {K : Type*} [Field K]
    {G F : Subgroup (GL (Fin n) K)} {g : GL (Fin n) K} :
    g ∈ associatedElements M G F ↔ g ∈ G ∧ g ∉ scalarSubgroup G ∧ associatedFan M G g = F :=
  Iff.rfl

/-- Under the hypotheses of Lemma `\ref{max}`, `g ∈ associatedElements M G F` if and only if
`g ∉ scalarSubgroup G` and `g` is associated with `F` in `G`. -/
theorem mem_associatedElements_iff_isAssociatedWith.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M)
    {g : GL (Fin n) K} {F : Subgroup (GL (Fin n) K)} :
    g ∈ associatedElements M G F ↔ g ∉ scalarSubgroup G ∧ IsAssociatedWith M G g F := by
  refine ⟨fun hg ↦ ?_, fun ⟨hg_ns, h_assoc⟩ ↦ ?_⟩
  · obtain ⟨hgG, hg_ns, hgF⟩ := mem_associatedElements_iff.mp hg
    obtain ⟨_, _, h_iff, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
    exact ⟨hg_ns, (h_iff F).mpr hgF.symm⟩
  · have hgG : g ∈ G := h_assoc.mem_group
    obtain ⟨_, _, h_iff, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
    exact mem_associatedElements_iff.mpr ⟨hgG, hg_ns, ((h_iff F).mp h_assoc).symm⟩

/-- Conjugation by `h ∈ G` preserves the cardinality of `associatedElements M G F`. -/
theorem associatedElements_conj (M : ℕ) {n : ℕ} {K : Type*} [Field K]
    {G F : Subgroup (GL (Fin n) K)} [Finite G] {h : GL (Fin n) K} (hh : h ∈ G) :
    (associatedElements M G (conjSubgroup h F)).ncard = (associatedElements M G F).ncard := by
  have hS1 : (associatedElements M G F).Finite := setFinite_of_subset (fun _ hg ↦ hg.1)
  have hS2 : (associatedElements M G (conjSubgroup h F)).Finite :=
    setFinite_of_subset (fun _ hg ↦ hg.1)
  rw [← hS2.coe_toFinset, Set.ncard_coe_finset, ← hS1.coe_toFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun g _ ↦ h⁻¹ * g * h) (fun g hg ↦ ?_) (fun g₁ _ g₂ _ h12 ↦ ?_)
    (fun g' hg' ↦ ?_)
  · rw [Set.Finite.mem_toFinset, mem_associatedElements_iff] at hg ⊢
    have h1 := associatedFan_conj M (G.inv_mem hh) g
    rw [hg.2.2, conjSubgroup_inv_conjSubgroup] at h1
    exact ⟨G.mul_mem (G.mul_mem (G.inv_mem hh) hg.1) hh,
      fun hsc ↦ hg.2.1 ((conj_mem_scalarSubgroup_iff (G.inv_mem hh) g).mp hsc), h1⟩
  · calc g₁ = h * (h⁻¹ * g₁ * h) * h⁻¹ := by group
      _ = g₂ := by rw [h12]; group
  · rw [Set.Finite.mem_toFinset, mem_associatedElements_iff] at hg'
    refine ⟨h * g' * h⁻¹, ?_, by group⟩; rw [Set.Finite.mem_toFinset, mem_associatedElements_iff]
    exact ⟨G.mul_mem (G.mul_mem hh hg'.1) (G.inv_mem hh),
      fun hsc ↦ hg'.2.1 ((conj_mem_scalarSubgroup_iff hh g').mp hsc),
      by rw [associatedFan_conj M hh g', hg'.2.2]⟩

/-- Lemma `\ref{enef}` (lines 317–323): suppose `scalarSubgroup G < F` and `F < ℱ`, where
`IsMFan M F` and `IsMaximalMFan M G ℱ`. Then the number of elements of `G` associated with `F` is
divisible by `Nat.card ℱ` and is at most `jordanStepFanIndex N_prev n M * Nat.card ℱ`. -/
theorem card_associated_intermediate_dvd_and_le.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M)
    {F ℱ : Subgroup (GL (Fin n) K)} (hΦF : scalarSubgroup G < F) (hFℱ : F < ℱ)
    (hMF : IsMFan M F) (hmaxℱ : IsMaximalMFan M G ℱ) :
    Nat.card ℱ ∣ (associatedElements M G F).ncard ∧
      (associatedElements M G F).ncard ≤ jordanStepFanIndex N_prev n M * Nat.card ℱ := by
  classical
  have hFG : F ≤ G := hFℱ.le.trans hmaxℱ.1; obtain ⟨ℱ₀, _, _, huniq_G, _, hidx_cF⟩ :=
    unique_maximal_mfan_of_not_le_scalar G hdiag hIH hM hFG hMF (not_le_of_gt hΦF)
  have hℱ_eq : ℱ = ℱ₀ := huniq_G ℱ hmaxℱ hFℱ.le; subst hℱ_eq; have hℱG : ℱ ≤ G := hmaxℱ.1
  let C := G ⊓ Subgroup.centralizer (F : Set (GL (Fin n) K))
  have hC_fin : Finite C := finite_of_le inf_le_left; let _ : Fintype C := Fintype.ofFinite C
  have hℱ_le_C : ℱ ≤ C := le_inf hℱG fun _ hx ↦
    Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ fan_comm_val hmaxℱ.2.1 (hFℱ.le hy) hx
  have hS_sub_C : associatedElements M G F ⊆ (C : Set (GL (Fin n) K)) := by
    rintro g ⟨hgG, hg_ns, hgF⟩
    obtain ⟨hmax_cg, _, _, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
    exact ⟨hgG, Subgroup.mem_centralizer_iff.mpr fun _ hx ↦
      (Subgroup.mem_centralizer_iff.mp ((hgF ▸ hmax_cg.1) hx).2 g (Set.mem_singleton g)).symm⟩
  have hmul_mem : ∀ g ∈ associatedElements M G F, ∀ f ∈ ℱ, g * f ∈ associatedElements M G F := by
    rintro g ⟨hgG, hg_ns, hgF⟩ f hfℱ
    have hcomm : ∀ (x : GL (Fin n) K), x * f = f * x → (g * f) * x = x * (g * f) → x * g = g * x :=
      fun x hxf hxgf ↦ by symm; calc g * x = g * (x * f) * f⁻¹ := by group
        _ = (x * (g * f)) * f⁻¹ := by rw [hxf, ← mul_assoc, hxgf]
        _ = x * g := by group
    have hgfG : g * f ∈ G := G.mul_mem hgG (hℱG hfℱ)
    have hgf_ns : g * f ∉ scalarSubgroup G := fun hgf_sc ↦
      not_le_of_gt hFℱ (hgF ▸ le_sSup ⟨le_inf_centralizer_singleton hℱG fun x hx ↦
        hcomm x (fan_comm_val hmaxℱ.2.1 hx hfℱ)
          (Subgroup.mem_center_iff.mp (scalarSubgroup_le_center G hgf_sc) x).symm, hmaxℱ.2.1⟩)
    obtain ⟨hmax_cgf, _, _, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgfG hgf_ns
    obtain ⟨hmax_cg, _, _, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
    have hF_le_Fgf : F ≤ associatedFan M G (g * f) :=
      le_sSup ⟨le_inf_centralizer_singleton hFG fun x hx ↦ by
        have hxg := Subgroup.mem_centralizer_iff.mp ((hgF ▸ hmax_cg.1) hx).2 g (Set.mem_singleton g)
        have hxf := fan_comm_val hmaxℱ.2.1 (hFℱ.le hx) hfℱ
        calc x * (g * f) = (x * g) * f := by group
          _ = g * (x * f) := by rw [← hxg]; group
          _ = (g * f) * x := by rw [hxf]; group, hMF⟩
    have hFgf_le_ℱ : associatedFan M G (g * f) ≤ ℱ := by
      obtain ⟨ℱ₁, hFgf_le_ℱ₁, hmax_ℱ₁, _, _, _⟩ := unique_maximal_mfan_of_not_le_scalar G hdiag
        hIH hM (hmax_cgf.1.trans inf_le_left) hmax_cgf.2.1
        (fun hle ↦ not_le_of_gt hΦF (hF_le_Fgf.trans hle))
      rwa [huniq_G ℱ₁ hmax_ℱ₁ (hF_le_Fgf.trans hFgf_le_ℱ₁)] at hFgf_le_ℱ₁
    have hFgf_le_cg :
        associatedFan M G (g * f) ≤ G ⊓ Subgroup.centralizer ({g} : Set (GL (Fin n) K)) :=
      le_inf_centralizer_singleton (hFgf_le_ℱ.trans hℱG) fun x hx ↦
        hcomm x (fan_comm_val hmaxℱ.2.1 (hFgf_le_ℱ hx) hfℱ)
          (Subgroup.mem_centralizer_iff.mp (hmax_cgf.1 hx).2 (g * f) (Set.mem_singleton _))
    exact ⟨hgfG, hgf_ns, le_antisymm (hgF ▸ le_sSup ⟨hFgf_le_cg, hmax_cgf.2.1⟩) hF_le_Fgf⟩
  let ℱ_sub : Subgroup C := ℱ.subgroupOf C
  let _ : Fintype (C ⧸ ℱ_sub) := Fintype.ofFinite (C ⧸ ℱ_sub)
  let T : Finset C := Finset.univ.filter (fun x : C ↦ x.1 ∈ associatedElements M G F)
  have hS_fin : (associatedElements M G F).Finite := setFinite_of_subset (fun _ hg ↦ hg.1)
  have hcard_T : (associatedElements M G F).ncard = T.card := by
    rw [← hS_fin.coe_toFinset, Set.ncard_coe_finset]
    exact Finset.card_bij (fun g hg ↦ (⟨g, hS_sub_C (hS_fin.mem_toFinset.mp hg)⟩ : C))
      (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_fin.mem_toFinset.mp hg⟩)
      (fun _ _ _ _ h12 ↦ congrArg Subtype.val h12)
      (fun x hx ↦ ⟨x.1, hS_fin.mem_toFinset.mpr (Finset.mem_filter.mp hx).2, rfl⟩)
  have hT_eq := card_coset_image_eq hℱ_le_C (fun x ↦ x ∈ associatedElements M G F)
    (fun _ _ hx _ hf ↦ hmul_mem _ hx _ hf)
  dsimp only at hT_eq; rw [hcard_T, hT_eq]; exact ⟨dvd_mul_left _ _, Nat.mul_le_mul_right _
    ((Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card]; exact hidx_cF))⟩

/-- Lemma `\ref{maxfan}` (lines 327–332): if `ℱ ≠ scalarSubgroup G` is a maximal `M`-fan in `G`,
then `scalarSubgroup G < ℱ`, the set of non-scalar elements of `G` associated with `ℱ` equals
`(G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K))) \ scalarSubgroup G`, its cardinality is
`Nat.card (G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K))) - Nat.card (scalarSubgroup G)`, and
`ℱ.relIndex (G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K))) ≤ jordanStepFanIndex N_prev n M`. -/
theorem card_associated_maximal_eq.{u} {n M : ℕ} {K : Type u} [Field K]
    (G : Subgroup (GL (Fin n) K)) [Finite G]
    (hdiag : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) K).IsDiagonalizable)
    {M_prev N_prev : ℕ → ℕ}
    (hIH : ∀ r, 0 < r → r < n → JordanIndHyp.{u} r (M_prev r) (N_prev r))
    (hM : jordanStepM M_prev N_prev n ≤ M)
    {ℱ : Subgroup (GL (Fin n) K)} (hmaxℱ : IsMaximalMFan M G ℱ) (hℱ_ne : ℱ ≠ scalarSubgroup G) :
    scalarSubgroup G < ℱ ∧ associatedElements M G ℱ =
        ((G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K)) : Subgroup (GL (Fin n) K)) :
          Set (GL (Fin n) K)) \ (scalarSubgroup G : Set (GL (Fin n) K)) ∧
      (associatedElements M G ℱ).ncard =
        Nat.card ↥(G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K))) -
          Nat.card (scalarSubgroup G) ∧
      ℱ.relIndex (G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K))) ≤
        jordanStepFanIndex N_prev n M := by
  have hℱ_ns : ¬ ℱ ≤ scalarSubgroup G := fun hle ↦ hℱ_ne (hmaxℱ.2.2 (scalarSubgroup G) inf_le_right
    (isMFan_scalarSubgroup (two_le_of_jordanStepM_le hM) G) hle)
  obtain ⟨ℱ₀, _, _, huniq_G, _, hidx_cℱ⟩ :=
    unique_maximal_mfan_of_not_le_scalar G hdiag hIH hM hmaxℱ.1 hmaxℱ.2.1 hℱ_ns
  have hℱ_eq : ℱ = ℱ₀ := huniq_G ℱ hmaxℱ le_rfl
  obtain ⟨f, hfℱ, hf_ns⟩ : ∃ f ∈ ℱ, f ∉ scalarSubgroup G := by
    by_contra hall; push Not at hall; exact hℱ_ns hall
  have hΦ_le_ℱ : scalarSubgroup G ≤ ℱ := by
    have hcf := centralizer_unique_maximal_mfan G hdiag hIH hM (hmaxℱ.1 hfℱ) hf_ns
    dsimp only at hcf
    exact (hcf.2.1 ℱ ⟨le_inf_centralizer_singleton hmaxℱ.1 fun x hx ↦ fan_comm_val hmaxℱ.2.1 hx hfℱ,
      hmaxℱ.2.1, fun F' hF' hMF' hle ↦ hmaxℱ.2.2 F' (hF'.trans inf_le_left) hMF' hle⟩) ▸
      hcf.2.2.2.1
  let C := G ⊓ Subgroup.centralizer (ℱ : Set (GL (Fin n) K)); have hset_eq :
      associatedElements M G ℱ = (C : Set (GL (Fin n) K)) \ (scalarSubgroup G : Set _) := by
    ext g; simp only [mem_associatedElements_iff, Set.mem_sdiff, SetLike.mem_coe, C,
      Subgroup.mem_inf]
    refine ⟨fun ⟨hgG, hg_ns, hgℱ⟩ ↦ ?_, fun ⟨⟨hgG, hgc⟩, hg_ns⟩ ↦ ?_⟩
    · obtain ⟨hmax_cg, _, _, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
      exact ⟨⟨hgG, Subgroup.mem_centralizer_iff.mpr fun x hx ↦
        (Subgroup.mem_centralizer_iff.mp (hmax_cg.1 (hgℱ.symm ▸ hx)).2 g
          (Set.mem_singleton g)).symm⟩, hg_ns⟩
    · obtain ⟨hmax_cg, _, _, _, _⟩ := centralizer_unique_maximal_mfan G hdiag hIH hM hgG hg_ns
      refine ⟨hgG, hg_ns, (hmaxℱ.2.2 (associatedFan M G g) (hmax_cg.1.trans inf_le_left) hmax_cg.2.1
        (le_sSup ⟨le_inf_centralizer_singleton hmaxℱ.1 fun x hx ↦
          Subgroup.mem_centralizer_iff.mp hgc x hx, hmaxℱ.2.1⟩)).symm⟩
  have hΦ_le_C : scalarSubgroup G ≤ C := hΦ_le_ℱ.trans (le_inf hmaxℱ.1 fun _ hx ↦
    Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ fan_comm_val hmaxℱ.2.1 hy hx)
  have hC_fin : Finite C := finite_of_le inf_le_left
  have hΦ_fin : Finite (scalarSubgroup G) := finite_of_le inf_le_right
  refine ⟨lt_of_le_of_ne hΦ_le_ℱ hℱ_ne.symm, hset_eq, ?_, by convert hidx_cℱ⟩
  rw [hset_eq, Set.ncard_sdiff (SetLike.coe_subset_coe.mpr hΦ_le_C)]
  exact congrArg₂ (· - ·) (Nat.card_coe_set_eq (C : Set (GL (Fin n) K))).symm
    (Nat.card_coe_set_eq (scalarSubgroup G : Set (GL (Fin n) K))).symm

end CountingLemmas

end Papers.arxiv_2305_00722
