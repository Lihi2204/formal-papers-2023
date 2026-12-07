module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Papers.arxiv_2301_11255.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Shifts of Finite Type, Co-Tile Subshifts, and Periodic Point Lifting

Formalizes Section 2.1 (Shifts of finite type) of Tom Meyerovitch, Shrey Sanadhya, and Yaar
Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis
2024:13) on top of the canonical carrier `SymbolicDynamics.FullShift.Subshift`.

## Main declarations

- `mem_funcStabilizer_iff_shift`, `ofWindowForbidden`,
  `isOfFiniteType_iff_exists_ofWindowForbidden`.
- `exists_periodic_ofWindowForbidden_int`, `exists_periodic_of_isOfFiniteType_int`.
- `stabilizerSubshift`, `isOfFiniteType_stabilizerSubshift`.
- `exists_isKPeriodicFunc_of_pred`, `exists_isKPeriodicFunc_of_rank_eq_pred`.
- `coTileSubshift`, `coTileSubshift_isOfFiniteType`,
  `jointCoTileSubshift`, `jointCoTileSubshift_isOfFiniteType`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 2.1**: Definition 2.9 (`main.tex:473-476`, `ofWindowForbidden`,
  `isOfFiniteType_iff_exists_ofWindowForbidden`), co-tile and joint co-tile SFTs
  (`coTileSubshift`, `jointCoTileSubshift`), Lemma 2.10 (`main.tex:492-493`,
  `exists_periodic_of_isOfFiniteType_int`), Lemma 2.11 and Eq. (7) (`main.tex:514-520`,
  `stabilizerSubshift`, `isOfFiniteType_stabilizerSubshift`), and Lemma 2.12 (`main.tex:557-560`,
  `exists_isKPeriodicFunc_of_pred`, `exists_isKPeriodicFunc_of_rank_eq_pred`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open SymbolicDynamics.FullShift
open scoped Cardinal

/-! ### 1. Shift-stabilizer bridge and window presentation of SFTs -/

section WindowPresentation

/-- An element `v : Γ` lies in `funcStabilizer f` if and only if `shift v f = f`. -/
theorem mem_funcStabilizer_iff_shift {Γ α : Type*} [AddCommGroup Γ] {f : Γ → α} {v : Γ} :
    v ∈ funcStabilizer f ↔ shift v f = f := by
  rw [mem_funcStabilizer_iff, funext_iff]
  exact forall_congr' fun x ↦ by rw [shift_apply, add_comm]

variable {A Γ : Type*} [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup Γ]

/-- The subshift on `Γ → A` defined by forbidding a set `𝓕 ⊆ A^W` of local configurations on a
finite window `W : Finset Γ`, i.e., `{x : Γ → A | ∀ v : Γ, (shift v x)|_W ∉ 𝓕}`. -/
def ofWindowForbidden (W : Finset Γ) (𝓕 : Set (W → A)) : Subshift A Γ where
  carrier := {x : Γ → A | ∀ v : Γ, (fun w : W ↦ shift v x w.1) ∉ 𝓕}
  isClosed := by
    have heq : {x : Γ → A | ∀ v : Γ, (fun w : W ↦ shift v x w.1) ∉ 𝓕} =
        ⋂ v : Γ, (fun x : Γ → A ↦ fun w : W ↦ x (v + w.1)) ⁻¹' 𝓕ᶜ := by
      ext x; simp [Set.mem_iInter, shift_apply]
    rw [heq]
    exact isClosed_iInter fun v ↦
      (isOpen_discrete 𝓕).isClosed_compl.preimage (continuous_pi fun w ↦ continuous_apply (v + w.1))
  mapsTo g _ hx v := by simpa only [shift_add] using hx (g + v)

theorem ofWindowForbidden_def (W : Finset Γ) (𝓕 : Set (W → A)) :
    (ofWindowForbidden W 𝓕 : Set (Γ → A)) =
      {x : Γ → A | ∀ v : Γ, (fun w : W ↦ shift v x w.1) ∉ 𝓕} := by rfl
@[simp, grind =]
theorem mem_ofWindowForbidden_iff {W : Finset Γ} {𝓕 : Set (W → A)} {x : Γ → A} :
    x ∈ ofWindowForbidden W 𝓕 ↔ ∀ v : Γ, (fun w : W ↦ shift v x w.1) ∉ 𝓕 := by exact Iff.rfl

/-- Over a finite inhabited discrete alphabet `A`, a subshift `X : Subshift A Γ` is of finite type
if and only if `X = ofWindowForbidden W 𝓕` for some finite window `W : Finset Γ` and forbidden
local-configuration set `𝓕 : Set (W → A)`. -/
theorem isOfFiniteType_iff_exists_ofWindowForbidden [Finite A] [Inhabited A] {X : Subshift A Γ} :
    X.IsOfFiniteType ↔ ∃ (W : Finset Γ) (𝓕 : Set (W → A)), X = ofWindowForbidden W 𝓕 := by
  refine ⟨fun hX ↦ ?_, fun ⟨W, 𝓕, hX⟩ ↦ ?_⟩
  · obtain ⟨W, F, hFW, rfl⟩ := hX.exists_hasWindow
    let 𝓕 : Set (W → A) :=
      {q : W → A | ∃ p, ∃ hp : p ∈ F, ∀ h : p.support, q ⟨h.1, hFW p hp h.2⟩ = p.config h.1}
    refine ⟨W, 𝓕, ?_⟩; ext x
    simp only [Subshift.mem_ofForbidden_iff, Pattern.occursInAt_iff, mem_ofWindowForbidden_iff,
      shift_apply, 𝓕, Set.mem_ofPred_eq]
    exact ⟨fun h v ⟨p, hp, hpq⟩ ↦ h p hp v fun u hu ↦ hpq ⟨u, hu⟩,
      fun h p hp v hoc ↦ h v ⟨p, hp, fun u ↦ hoc u.1 u.2⟩⟩
  · subst hX; classical
    refine Subshift.HasWindow.isOfFiniteType (W := W) ?_
    let mkPat : (W → A) → Pattern A Γ := fun q ↦
      ⟨fun g ↦ if hg : g ∈ W then q ⟨g, hg⟩ else default, W, fun _ hg ↦ dite_eq_right hg⟩
    refine ⟨mkPat '' 𝓕, ?_, ?_⟩
    · rintro _ ⟨_, _, rfl⟩; exact Subset.rfl
    · ext x
      simp only [mem_ofWindowForbidden_iff, Subshift.mem_ofForbidden_iff, Set.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Pattern.occursInAt_iff,
        shift_apply, mkPat]
      refine ⟨fun h q hq v hoc ↦ h v ?_, fun h v hmem ↦ h _ hmem v fun u hu ↦ by simp [hu]⟩
      have hq_eq : (fun w : W ↦ x (v + w.1)) = q :=
        funext fun w ↦ by simpa [w.2] using hoc w.1 w.2
      rwa [hq_eq]

end WindowPresentation

/-! ### 2. Periodic points in `ℤ`-SFTs (Lemma 2.10) -/

section IntSFTPeriodic

/-- Every nonempty window-defined `ℤ`-subshift over a finite discrete alphabet admits a positive
integer period `p > 0` and a `p`-periodic configuration `x ∈ ofWindowForbidden W 𝓕`. -/
theorem exists_periodic_ofWindowForbidden_int {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (W : Finset ℤ) (𝓕 : Set (W → A))
    (hne : (ofWindowForbidden W 𝓕 : Set (ℤ → A)).Nonempty) :
    ∃ x ∈ ofWindowForbidden W 𝓕, ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, x (n + (p : ℤ)) = x n := by
  obtain ⟨x₀, hx₀⟩ := hne
  let m₀ : ℤ := if hW : W.Nonempty then W.min' hW else 0
  let N : ℕ := if hW : W.Nonempty then (W.max' hW - W.min' hW).toNat + 1 else 0
  have hW_bounds : ∀ w ∈ W, m₀ ≤ w ∧ w < m₀ + (N : ℤ) := fun w hw ↦ by
    have hW : W.Nonempty := ⟨w, hw⟩; simp only [m₀, N, hW, ↓reduceDIte]
    have := Finset.min'_le W w hw; have := Finset.le_max' W w hw; omega
  let block : ℕ → (Fin N → A) := fun k r ↦ x₀ ((k : ℤ) + m₀ + (r.1 : ℤ))
  obtain ⟨a, b, hab, hblk⟩ := Finite.exists_ne_map_eq_of_infinite block
  obtain ⟨i, j, hij, hij_eq⟩ : ∃ i j : ℕ, i < j ∧ block i = block j :=
    (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨a, b, h, hblk⟩) (fun h ↦ ⟨b, a, h, hblk.symm⟩)
  let p : ℕ := j - i
  have hp_pos : 0 < p := by omega
  have hstep : ∀ r : ℕ, r < N →
      x₀ ((i : ℤ) + m₀ + (r : ℤ)) = x₀ ((i : ℤ) + m₀ + ((p + r : ℕ) : ℤ)) := fun r hr ↦ by
    have h := congrFun hij_eq ⟨r, hr⟩; dsimp only [block] at h
    rwa [show ((j : ℤ) + m₀ + (r : ℤ)) = (i : ℤ) + m₀ + ((p + r : ℕ) : ℤ) by omega] at h
  have hmod_agree : ∀ s : ℕ, s < p + N →
      x₀ ((i : ℤ) + m₀ + ((s % p : ℕ) : ℤ)) = x₀ ((i : ℤ) + m₀ + (s : ℤ)) := fun s ↦ by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro hs
      by_cases hsp : s < p
      · rw [Nat.mod_eq_of_lt hsp]
      · let r : ℕ := s - p
        have hsr : p + r = s := by omega
        rw [show s % p = r % p by rw [← hsr, Nat.add_mod_left],
          ih r (by omega) (by omega), hstep r (by omega), hsr]
  let x : ℤ → A := fun n ↦ x₀ ((i : ℤ) + m₀ + (n - m₀) % (p : ℤ))
  refine ⟨x, mem_ofWindowForbidden_iff.mpr fun v ↦ ?_, p, hp_pos, fun n ↦ ?_⟩
  · let q : ℕ := (v % (p : ℤ)).toNat
    have h0 : 0 ≤ v % (p : ℤ) := Int.emod_nonneg v (by omega)
    have h1 : v % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos v (by omega)
    have hq_int : (q : ℤ) = v % (p : ℤ) := by omega
    let t : ℤ := (i : ℤ) + (q : ℤ)
    have hshift_eq : (fun w : W ↦ shift v x w.1) = (fun w : W ↦ shift t x₀ w.1) :=
      funext fun w ↦ by
        obtain ⟨hw_lo, hw_hi⟩ := hW_bounds w.1 w.2
        let u : ℕ := (w.1 - m₀).toNat
        have hu_int : (u : ℤ) = w.1 - m₀ := by omega
        simp only [shift_apply, x]
        have hrem : (v + w.1 - m₀) % (p : ℤ) = (((q + u) % p : ℕ) : ℤ) := by
          rw [show v + w.1 - m₀ = v + (w.1 - m₀) by ring, Int.add_emod, ← hq_int, ← hu_int,
            ← Int.emod_eq_of_lt (a := (q : ℤ)) (b := (p : ℤ)) (by omega) (by omega),
            ← Int.add_emod, ← Nat.cast_add, ← Int.natCast_mod]
        rw [hrem, hmod_agree (q + u) (by omega)]; congr 1; omega
    rw [hshift_eq]; exact mem_ofWindowForbidden_iff.mp hx₀ t
  · simp only [x]; rw [show n + (p : ℤ) - m₀ = (n - m₀) + (p : ℤ) by ring, Int.add_emod_right]

/-- Every nonempty `ℤ`-subshift of finite type over a finite discrete alphabet admits a periodic
point `x ∈ X`, which in particular is `1`-periodic. -/
theorem exists_periodic_of_isOfFiniteType_int {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] {X : Subshift A ℤ}
    (hX : X.IsOfFiniteType) (hne : (X : Set (ℤ → A)).Nonempty) :
    ∃ x ∈ X, (∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, x (n + (p : ℤ)) = x n) ∧
      IsKPeriodicFunc 1 x := by
  obtain ⟨W, 𝓕, rfl⟩ := isOfFiniteType_iff_exists_ofWindowForbidden.mp hX
  obtain ⟨x, hx, p, hp_pos, hp_per⟩ := exists_periodic_ofWindowForbidden_int W 𝓕 hne
  refine ⟨x, hx, ⟨p, hp_pos, hp_per⟩, ?_⟩
  rw [isKPeriodicFunc_iff, Nat.cast_one]
  let u : funcStabilizer x := ⟨(p : ℤ), hp_per⟩
  have hli : LinearIndependent ℤ ![u] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
    have hval : g 0 • (p : ℤ) = 0 := congrArg Subtype.val hg
    rw [smul_eq_mul] at hval; exact (mul_eq_zero.mp hval).resolve_right (by omega)
  have hcard := hli.cardinal_le_rank
  rwa [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_one] at hcard

end IntSFTPeriodic

/-! ### 3. Stabilizer subshift (`lem:stab_SFT`) and periodic lifting -/

section StabilizerSubshift

variable {A Γ : Type*} [TopologicalSpace A] [DiscreteTopology A] [AddCommGroup Γ]

/-- Given `X : Subshift A Γ` and `Γ₀ : AddSubgroup Γ`, the **stabilizer subshift**
`stabilizerSubshift X Γ₀` consists of all `x ∈ X` with `Γ₀ ≤ funcStabilizer x`. -/
def stabilizerSubshift (X : Subshift A Γ) (Γ₀ : AddSubgroup Γ) : Subshift A Γ where
  carrier := {x : Γ → A | x ∈ X ∧ Γ₀ ≤ funcStabilizer x}
  isClosed := by
    have heq : {x : Γ → A | x ∈ X ∧ Γ₀ ≤ funcStabilizer x} =
        (X : Set (Γ → A)) ∩ ⋂ (γ : Γ₀) (v : Γ), {x : Γ → A | x (v + γ.1) = x v} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
      exact and_congr_right fun _ ↦ ⟨fun h γ hγ v ↦ (@h γ hγ) v, fun h γ hγ v ↦ h γ hγ v⟩
    rw [heq]
    exact X.isClosed.inter <| isClosed_iInter fun γ ↦ isClosed_iInter fun v ↦
      isClosed_eq (continuous_apply (v + γ.1)) (continuous_apply v)
  mapsTo g _ hx := ⟨X.mapsTo g hx.1, fun _ hγ v ↦ by
    rw [shift_apply, shift_apply, ← add_assoc]; exact hx.2 hγ (g + v)⟩

theorem stabilizerSubshift_def (X : Subshift A Γ) (Γ₀ : AddSubgroup Γ) :
    (stabilizerSubshift X Γ₀ : Set (Γ → A)) =
      {x : Γ → A | x ∈ X ∧ Γ₀ ≤ funcStabilizer x} := by rfl
@[simp, grind =]
theorem mem_stabilizerSubshift_iff {X : Subshift A Γ} {Γ₀ : AddSubgroup Γ} {x : Γ → A} :
    x ∈ stabilizerSubshift X Γ₀ ↔ x ∈ X ∧ Γ₀ ≤ funcStabilizer x := by exact Iff.rfl

/-- Over a finitely generated abelian group `Γ` and finite discrete alphabet `A`, if `X` is a
subshift of finite type then so is `stabilizerSubshift X Γ₀` for every subgroup `Γ₀ ≤ Γ`. -/
theorem isOfFiniteType_stabilizerSubshift [AddGroup.FG Γ] [Finite A] [Inhabited A]
    {X : Subshift A Γ} (hX : X.IsOfFiniteType) (Γ₀ : AddSubgroup Γ) :
    (stabilizerSubshift X Γ₀).IsOfFiniteType := by
  classical
  have _ : Module.Finite ℤ Γ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  obtain ⟨S, hS⟩ := (inferInstance : IsNoetherian ℤ Γ).noetherian Γ₀.toIntSubmodule
  let W : Finset Γ := insert 0 S
  let 𝓕 : Set (W → A) :=
    {q : W → A |
      ∃ s : S, q ⟨s.1, Finset.mem_insert_of_mem s.2⟩ ≠ q ⟨0, Finset.mem_insert_self 0 S⟩}
  have heq : stabilizerSubshift X Γ₀ = X ⊓ ofWindowForbidden W 𝓕 := by
    ext x; rw [mem_stabilizerSubshift_iff, Subshift.mem_inf, mem_ofWindowForbidden_iff]
    refine and_congr_right fun _ ↦ ?_
    have hspan : Γ₀ ≤ funcStabilizer x ↔
        (S : Set Γ) ⊆ (funcStabilizer x : Set Γ) := by
      change Γ₀.toIntSubmodule ≤ (funcStabilizer x).toIntSubmodule ↔ _
      rw [← hS, Submodule.span_le]; rfl
    rw [hspan]; simp only [𝓕, Set.mem_ofPred_eq, shift_apply, add_zero, Subtype.exists, not_exists]
    exact ⟨fun h v γ hγ hne ↦ hne (h hγ v), fun h γ hγ v ↦ by_contra fun hne ↦ h v γ hγ hne⟩
  exact heq ▸ hX.inf (isOfFiniteType_iff_exists_ofWindowForbidden.mpr ⟨W, 𝓕, rfl⟩)

end StabilizerSubshift

section PeriodicLiftingFromPredRank

private theorem rank_sup_zmultiples_ge_of_forall_smul_notMem {Γ : Type*} [AddCommGroup Γ]
    {d : ℕ} (hd : 1 ≤ d) {Γ₀ : AddSubgroup Γ}
    (hΓ₀ : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ Γ₀)
    {w : Γ} (hw : ∀ r : ℤ, r ≠ 0 → r • w ∉ Γ₀) :
    (d : Cardinal) ≤ Module.rank ℤ (Γ₀ ⊔ AddSubgroup.zmultiples w : AddSubgroup Γ) := by
  let Zw : AddSubgroup Γ := AddSubgroup.zmultiples w
  have hinf_bot : (Γ₀.toIntSubmodule ⊓ Zw.toIntSubmodule : Submodule ℤ Γ) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u ⟨hu₀, huw⟩
    obtain ⟨r, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp huw
    by_contra hne; exact hw r (fun hr0 ↦ hne (by simp [hr0])) hu₀
  have hZw_rank : (1 : Cardinal) ≤ Module.rank ℤ Zw := by
    let w₀ : Zw := ⟨w, AddSubgroup.mem_zmultiples w⟩
    have hli : LinearIndependent ℤ ![w₀] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
      have hg_val : g 0 • w = 0 := congrArg Subtype.val hg
      by_contra hg0; exact hw (g 0) hg0 (hg_val.symm ▸ Γ₀.zero_mem)
    have hcard := hli.cardinal_lift_le_rank
    rwa [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_one, Cardinal.lift_one,
      Cardinal.lift_id'] at hcard
  have hgrass := Submodule.rank_sup_add_rank_inf_eq Γ₀.toIntSubmodule Zw.toIntSubmodule
  have hsup_eq : Module.rank ℤ (Γ₀.toIntSubmodule ⊔ Zw.toIntSubmodule : Submodule ℤ Γ) =
      Module.rank ℤ (Γ₀ ⊔ Zw : AddSubgroup Γ) :=
    (LinearEquiv.ofEq (Γ₀.toIntSubmodule ⊔ Zw.toIntSubmodule) (Γ₀ ⊔ Zw).toIntSubmodule
      (by ext u; simp [Submodule.mem_sup])).rank_eq
  rw [hsup_eq, hinf_bot, rank_bot, add_zero] at hgrass
  have hd_split : (d : Cardinal) = ((d - 1 : ℕ) : Cardinal) + 1 := by norm_cast; omega
  rw [hd_split, hgrass]; exact add_le_add hΓ₀ hZw_rank

private theorem exists_periodic_extension_of_independent_dir {A Γ : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] [AddCommGroup Γ] [AddGroup.FG Γ]
    {X : Subshift A Γ} (hX : X.IsOfFiniteType) {Γ₀ : AddSubgroup Γ} {z : Γ → A}
    (hzX : z ∈ X) (hz₀ : Γ₀ ≤ funcStabilizer z) {v : Γ}
    (hv : ∀ r : ℤ, r ≠ 0 → r • v ∉ Γ₀)
    (hH_fi : (Γ₀ ⊔ AddSubgroup.zmultiples v).FiniteIndex) :
    ∃ x ∈ X, ∃ p : ℕ, 0 < p ∧
      Γ₀ ≤ funcStabilizer x ∧ (p : ℤ) • v ∈ funcStabilizer x := by
  let H : AddSubgroup Γ := Γ₀ ⊔ AddSubgroup.zmultiples v
  have : Finite (Γ ⧸ H) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hH_fi
  classical
  let Q := Γ ⧸ H; let _ : Fintype Q := Fintype.ofFinite Q
  let mkQ : Γ →+ Q := QuotientAddGroup.mk' H
  let rep : Q → Γ := Function.surjInv QuotientAddGroup.mk_surjective
  have hrep : ∀ q : Q, mkQ (rep q) = q := Function.surjInv_eq QuotientAddGroup.mk_surjective
  have hex : ∀ u : Γ, ∃ n : ℤ, (u - rep (mkQ u)) - n • v ∈ Γ₀ := fun u ↦ by
    have hmemH : u - rep (mkQ u) ∈ H := (QuotientAddGroup.eq_zero_iff _).mp
      (show mkQ (u - rep (mkQ u)) = 0 by rw [map_sub, hrep, sub_self])
    obtain ⟨_, hγ, _, hz', hsum⟩ := AddSubgroup.mem_sup.mp hmemH
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
    exact ⟨n, by rwa [← hsum, add_sub_cancel_right]⟩
  let nCoord : Γ → ℤ := fun u ↦ (hex u).choose
  have hnCoord : ∀ u : Γ, (u - rep (mkQ u)) - nCoord u • v ∈ Γ₀ := fun u ↦ (hex u).choose_spec
  have coord_eq : ∀ {u : Γ} {q : Q} {m : ℤ},
      (u - rep q) - m • v ∈ Γ₀ → mkQ u = q ∧ nCoord u = m := fun {u q m} hm ↦ by
    have huH : u - rep q ∈ H := sub_add_cancel (u - rep q) (m • v) ▸
      AddSubgroup.add_mem_sup hm (AddSubgroup.mem_zmultiples_iff.mpr ⟨m, rfl⟩)
    have hq_eq : mkQ u = q := by
      have h0 : mkQ (u - rep q) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr huH
      rwa [map_sub, hrep, sub_eq_zero] at h0
    refine ⟨hq_eq, ?_⟩; subst hq_eq
    have hsub := Γ₀.sub_mem hm (hnCoord u)
    rw [sub_sub_sub_cancel_left, ← sub_smul] at hsub
    by_contra hne; exact hv (nCoord u - m) (sub_ne_zero.mpr hne) hsub
  have coord_of_gamma : ∀ (u : Γ) {γ₀ : Γ}, γ₀ ∈ Γ₀ →
      mkQ (u + γ₀) = mkQ u ∧ nCoord (u + γ₀) = nCoord u := fun u {γ₀} hγ₀ ↦
    coord_eq <| by
      rw [show (u + γ₀ - rep (mkQ u)) - nCoord u • v =
        ((u - rep (mkQ u)) - nCoord u • v) + γ₀ by abel]
      exact Γ₀.add_mem (hnCoord u) hγ₀
  have coord_of_zsmul : ∀ (k : ℤ) (u : Γ),
      mkQ (k • v + u) = mkQ u ∧ nCoord (k • v + u) = k + nCoord u := fun k u ↦
    coord_eq <| by
      rw [show (k • v + u - rep (mkQ u)) - (k + nCoord u) • v =
        (u - rep (mkQ u)) - nCoord u • v by rw [add_zsmul]; abel]
      exact hnCoord u
  obtain ⟨W₀, 𝓕₀, hX₀⟩ :=
    isOfFiniteType_iff_exists_ofWindowForbidden.mp (isOfFiniteType_stabilizerSubshift hX Γ₀)
  let extMap : (ℤ → (Q → A)) → (Γ → A) := fun y u ↦ y (nCoord u) (mkQ u)
  let rhoMap : (Γ → A) → (ℤ → (Q → A)) := fun x k q ↦ x (k • v + rep q)
  have hext_stab : ∀ y : ℤ → (Q → A), Γ₀ ≤ funcStabilizer (extMap y) :=
    fun y _ hγ₀ u ↦ by
      obtain ⟨hq_eq, hn_eq⟩ := coord_of_gamma u hγ₀; simp only [extMap, hq_eq, hn_eq]
  have hext_rho_z : extMap (rhoMap z) = z := funext fun u ↦ by
    simp only [extMap, rhoMap]
    exact (hz₀ (hnCoord u) (nCoord u • v + rep (mkQ u))).symm.trans
      (congrArg z (by abel))
  let W₁ : Finset ℤ :=
    (Finset.univ : Finset (Q × W₀)).image fun p ↦ nCoord (rep p.1 + p.2.1)
  have hmem_W₁ : ∀ (q : Q) (w : W₀), nCoord (rep q + w.1) ∈ W₁ := fun q w ↦
    Finset.mem_image.mpr ⟨(q, w), Finset.mem_univ _, rfl⟩
  let 𝓕₁ : Set (W₁ → (Q → A)) :=
    {P : W₁ → (Q → A) | ∃ q : Q,
      (fun w : W₀ ↦ P ⟨nCoord (rep q + w.1), hmem_W₁ q w⟩ (mkQ (rep q + w.1))) ∈ 𝓕₀}
  have hmem_iff : ∀ y : ℤ → (Q → A),
      y ∈ ofWindowForbidden W₁ 𝓕₁ ↔ extMap y ∈ stabilizerSubshift X Γ₀ := fun y ↦ by
    rw [hX₀, mem_ofWindowForbidden_iff, mem_ofWindowForbidden_iff]
    simp only [𝓕₁, Set.mem_ofPred_eq, not_exists, shift_apply]
    refine ⟨fun hy g ↦ ?_, fun hy m q ↦ ?_⟩
    · have hg_eq : ∀ w : W₀, extMap y (g + w.1) =
          y (nCoord g + nCoord (rep (mkQ g) + w.1)) (mkQ (rep (mkQ g) + w.1)) := fun w ↦ by
        rw [show g + w.1 = (nCoord g • v + (rep (mkQ g) + w.1)) +
          ((g - rep (mkQ g)) - nCoord g • v) by abel, hext_stab y (hnCoord g)]
        obtain ⟨hq_eq, hn_eq⟩ := coord_of_zsmul (nCoord g) (rep (mkQ g) + w.1)
        simp only [extMap, hq_eq, hn_eq]
      simpa only [hg_eq] using hy (nCoord g) (mkQ g)
    · have hmq : ∀ w : W₀, y (m + nCoord (rep q + w.1)) (mkQ (rep q + w.1)) =
          extMap y ((m • v + rep q) + w.1) := fun w ↦ by
        rw [add_assoc]; obtain ⟨hq_eq, hn_eq⟩ := coord_of_zsmul m (rep q + w.1)
        simp only [extMap, hq_eq, hn_eq]
      simpa only [hmq] using hy (m • v + rep q)
  have hne₁ : (ofWindowForbidden W₁ 𝓕₁ : Set (ℤ → (Q → A))).Nonempty :=
    ⟨rhoMap z, (hmem_iff (rhoMap z)).mpr (hext_rho_z.symm ▸ mem_stabilizerSubshift_iff.mpr
      ⟨hzX, hz₀⟩)⟩
  obtain ⟨y, hy, p, hp_pos, hp_per⟩ := exists_periodic_ofWindowForbidden_int W₁ 𝓕₁ hne₁
  refine ⟨extMap y, (mem_stabilizerSubshift_iff.mp ((hmem_iff y).mp hy)).1, p, hp_pos,
    hext_stab y, mem_funcStabilizer_iff.mpr fun u ↦ ?_⟩
  rw [add_comm u ((p : ℤ) • v)]
  obtain ⟨hq_eq, hn_eq⟩ := coord_of_zsmul (p : ℤ) u
  simp only [extMap, hq_eq, hn_eq]; rw [add_comm (p : ℤ) (nCoord u)]
  exact congrFun (hp_per (nCoord u)) (mkQ u)

variable {A Γ : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [AddCommGroup Γ] [AddGroup.FG Γ]

/-- Over a finitely generated abelian group `Γ` of `ℤ`-rank `d`, if a `Γ`-subshift of finite type
`X` contains a `(d - 1)`-periodic point, then `X` contains a `d`-periodic point (whose stabilizer
has finite index in `Γ`). -/
theorem exists_isKPeriodicFunc_of_pred {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal))
    {X : Subshift A Γ} (hX : X.IsOfFiniteType)
    (hz : ∃ z ∈ X, IsKPeriodicFunc (d - 1) z) :
    ∃ x ∈ X, IsKPeriodicFunc d x ∧ (funcStabilizer x).FiniteIndex := by
  obtain ⟨z, hzX, hz_per⟩ := hz
  let Γ₀ : AddSubgroup Γ := funcStabilizer z
  by_cases hfull : (d : Cardinal) ≤ Module.rank ℤ Γ₀
  · exact ⟨z, hzX, hfull, (finiteIndex_iff_le_rank_of_fg hΓ Γ₀).mpr hfull⟩
  · push Not at hfull
    have hd_pos : 1 ≤ d := by
      by_contra hd0; have hd0' : d = 0 := by omega
      subst hd0'; exact not_lt_of_ge zero_le hfull
    obtain ⟨v, hv⟩ := Submodule.exists_smul_notMem_of_rank_lt (hΓ ▸ hfull :
      Module.rank ℤ Γ₀.toIntSubmodule < Module.rank ℤ Γ)
    have hH_fi : (Γ₀ ⊔ AddSubgroup.zmultiples v).FiniteIndex :=
      (finiteIndex_iff_le_rank_of_fg hΓ _).mpr
        (rank_sup_zmultiples_ge_of_forall_smul_notMem hd_pos hz_per hv)
    obtain ⟨x, hxX, p, hp_pos, hΓ₀_le, hpv_mem⟩ :=
      exists_periodic_extension_of_independent_dir hX hzX le_rfl hv hH_fi
    have hpv_notMem : ∀ r : ℤ, r ≠ 0 → r • ((p : ℤ) • v) ∉ Γ₀ := fun r hr hmem ↦ by
      rw [← mul_zsmul] at hmem; exact hv (r * (p : ℤ)) (mul_ne_zero hr (by omega)) hmem
    have hsub_stab : Γ₀ ⊔ AddSubgroup.zmultiples ((p : ℤ) • v) ≤ funcStabilizer x :=
      sup_le hΓ₀_le (AddSubgroup.zmultiples_le.mpr hpv_mem)
    have hd_le_x : (d : Cardinal) ≤ Module.rank ℤ (funcStabilizer x) :=
      (rank_sup_zmultiples_ge_of_forall_smul_notMem hd_pos hz_per hpv_notMem).trans
        (Submodule.rank_mono (show (Γ₀ ⊔ AddSubgroup.zmultiples ((p : ℤ) • v)).toIntSubmodule ≤
          (funcStabilizer x).toIntSubmodule from hsub_stab))
    exact ⟨x, hxX, hd_le_x, (finiteIndex_iff_le_rank_of_fg hΓ _).mpr hd_le_x⟩

/-- Specialization of `exists_isKPeriodicFunc_of_pred` when the stabilizer of `z ∈ X` has exact
`ℤ`-rank `d - 1`. -/
theorem exists_isKPeriodicFunc_of_rank_eq_pred {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal))
    {X : Subshift A Γ} (hX : X.IsOfFiniteType)
    (hz : ∃ z ∈ X, Module.rank ℤ (funcStabilizer z) = ((d - 1 : ℕ) : Cardinal)) :
    ∃ x ∈ X, IsKPeriodicFunc d x ∧ (funcStabilizer x).FiniteIndex :=
  let ⟨z, hzX, hrank⟩ := hz
  exists_isKPeriodicFunc_of_pred hΓ hX ⟨z, hzX, hrank.symm.le⟩

end PeriodicLiftingFromPredRank

/-! ### 4. Co-tile and joint co-tile subshifts of finite type -/

section CoTileSubshift

variable {Γ : Type*} [AddCommGroup Γ]

/-- The subshift on `Γ → Bool` of `{0, 1}`-configurations whose support `{g : Γ | x g = true}` is
a co-tile for `F : Finset Γ`. -/
def coTileSubshift (F : Finset Γ) : Subshift Bool Γ :=
  ofWindowForbidden (F.map ⟨Neg.neg, neg_injective⟩)
    {q : (F.map ⟨Neg.neg, neg_injective⟩) → Bool |
      ∑ w : F.map ⟨Neg.neg, neg_injective⟩, (if q w then (1 : ℤ) else 0) ≠ 1}
theorem coTileSubshift_def (F : Finset Γ) :
    coTileSubshift F =
      ofWindowForbidden (F.map ⟨Neg.neg, neg_injective⟩)
        {q : (F.map ⟨Neg.neg, neg_injective⟩) → Bool |
          ∑ w : F.map ⟨Neg.neg, neg_injective⟩, (if q w then (1 : ℤ) else 0) ≠ 1} := by rfl
@[simp, grind =]
theorem mem_coTileSubshift_iff {F : Finset Γ} {x : Γ → Bool} :
    x ∈ coTileSubshift F ↔ IsCoTile (F : Set Γ) {g : Γ | x g = true} := by
  rw [coTileSubshift_def, mem_ofWindowForbidden_iff,
    isCoTile_coe_iff_finsetIndConv_int_eq_one, funext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, not_ne_iff, shift_apply, finsetIndConv_apply, Pi.one_apply]
  have hsum :
      (∑ w : F.map ⟨Neg.neg, neg_injective⟩, (if x (v + w.1) then (1 : ℤ) else 0)) =
      ∑ y ∈ F, Set.indicator {g : Γ | x g = true} (1 : Γ → ℤ) (v - y) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (F.map ⟨Neg.neg, neg_injective⟩)
      (fun u ↦ if x (v + u) then (1 : ℤ) else 0), Finset.sum_map]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, ← sub_eq_add_neg]
    by_cases hxy : x (v - y) = true <;> simp [hxy]
  rw [hsum]

/-- For every finite subset `F : Finset Γ`, `coTileSubshift F` is a subshift of finite type. -/
theorem coTileSubshift_isOfFiniteType (F : Finset Γ) : (coTileSubshift F).IsOfFiniteType :=
  isOfFiniteType_iff_exists_ofWindowForbidden.mpr ⟨_, _, rfl⟩

/-- The subshift on `Γ → Bool` of `{0, 1}`-configurations whose support `{g : Γ | x g = true}` is
a joint co-tile for an indexed family `F : ι → Finset Γ`. -/
def jointCoTileSubshift {ι : Type*} (F : ι → Finset Γ) : Subshift Bool Γ :=
  ⨅ i : ι, coTileSubshift (F i)
theorem jointCoTileSubshift_def {ι : Type*} (F : ι → Finset Γ) :
    jointCoTileSubshift F = ⨅ i : ι, coTileSubshift (F i) := by rfl
@[simp, grind =]
theorem mem_jointCoTileSubshift_iff {ι : Type*} {F : ι → Finset Γ} {x : Γ → Bool} :
    x ∈ jointCoTileSubshift F ↔
      IsJointCoTile (fun i : ι ↦ (F i : Set Γ)) {g : Γ | x g = true} := by
  rw [jointCoTileSubshift_def, iInf, Subshift.mem_sInf, Set.forall_mem_range, isJointCoTile_iff]
  exact forall_congr' fun _ ↦ mem_coTileSubshift_iff

/-- Over any finite index type `ι`, `jointCoTileSubshift F` is a subshift of finite type. -/
theorem jointCoTileSubshift_isOfFiniteType {ι : Type*} [Finite ι] (F : ι → Finset Γ) :
    (jointCoTileSubshift F).IsOfFiniteType := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, (s.inf fun i ↦ coTileSubshift (F i)).IsOfFiniteType ∧
      ∀ x : Γ → Bool,
        x ∈ s.inf (fun i ↦ coTileSubshift (F i)) ↔ ∀ i ∈ s, x ∈ coTileSubshift (F i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by rw [Finset.inf_empty]; exact Subshift.isOfFiniteType_top, fun _ ↦ by simp⟩
    | insert a s _ ih =>
      exact ⟨by rw [Finset.inf_insert]; exact (coTileSubshift_isOfFiniteType (F a)).inf ih.1,
        fun x ↦ by rw [Finset.inf_insert, Subshift.mem_inf, ih.2, Finset.forall_mem_insert]⟩
  have heq :
      (Finset.univ : Finset ι).inf (fun i ↦ coTileSubshift (F i)) = jointCoTileSubshift F := by
    ext x; rw [(hfin Finset.univ).2, mem_jointCoTileSubshift_iff, isJointCoTile_iff]
    exact ⟨fun h i ↦ mem_coTileSubshift_iff.mp (h i (Finset.mem_univ i)),
      fun h i _ ↦ mem_coTileSubshift_iff.mpr (h i)⟩
  exact heq ▸ (hfin Finset.univ).1

end CoTileSubshift

end Papers.arxiv_2301_11255
