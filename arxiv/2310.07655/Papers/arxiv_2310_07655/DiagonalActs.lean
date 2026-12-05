module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Victoria Gould, Craig Miller,
   Thomas Quinn‐Gregson, Nik Ruškuc, "On the diameter of semigroups of transformations and
   partitions", arXiv:2310.07655, https://arxiv.org/abs/2310.07655, DOI:
   https://doi.org/10.1112/jlms.12944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07655.DiameterDuals
public import PaperLib.GroupTheory.Semigroup.StarredGreen
public import Mathlib.GroupTheory.Finiteness

/-!
# $\mathcal{L}^*$-Simple Semigroups and Diagonal Acts

This module formalizes the remaining preliminary results from Section 2 (`\label{subsec:diameter}`
and `\label{subsec:summary}`) of `arXiv:2310.07655`, together with their left–right duals:

- $\mathcal{L}^*$-simple and $\mathcal{R}^*$-simple semigroups (`IsLStarSimple`, `IsRStarSimple`),
  countability and finite-diameter characterizations, countably
  generated congruences (Remark), and finitely generated infinite groups
  (`isRightUniversalFG_of_group_fg`, `rightDiameter_eq_top_of_infinite_group`, via
  Pastijn's oversemigroup embedding and Dandan et al. Proposition 2.7 proved directly).
- Diagonal right and left $S$-acts (`IsDiagonalRightGen`, `IsDiagonalRightFG`,
  `IsDiagonalRightMonogenic`, `IsDiagonalLeftGen`, `IsDiagonalLeftFG`,
  `IsDiagonalLeftMonogenic`), `MulEquiv` invariance, and Gould et al.'s characterization of
  diameter `1`.

## Source correspondence

- `main.tex` (`arXiv:2310.07655`):
  - `\label{prop:L*-simple}`: `countable_of_isLStarSimple_isRightUniversalFG`,
    `finite_iff_rightDiameter_lt_top_of_isLStarSimple` (and `\mathcal{R}^*` duals)
  - Remark (`main.tex:374-377`): `isRightUniversalFG_of_group_fg`,
    `rightDiameter_eq_top_of_infinite_group`,
    `countable_iff_isRightUniversalCG_of_isLStarSimple` (and duals)
  - `\label{prop:diagonal,diameter}`: `isDiagonalRightFG_iff_rightDiameter_eq_one`,
    `isDiagonalLeftFG_iff_leftDiameter_eq_one`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07655

open Semigroup PaperLib.Semigroup

section LStarSimple

/-- A semigroup `S` is `L^*`-simple if `GreenLStar a b` holds for all `a, b : S`. -/
def IsLStarSimple (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, GreenLStar a b

lemma isLStarSimple_def (S : Type*) [Semigroup S] :
    IsLStarSimple S = ∀ a b : S, GreenLStar a b := by rfl

@[simp] theorem isLStarSimple_iff {S : Type*} [Semigroup S] :
    IsLStarSimple S ↔ ∀ a b : S, GreenLStar a b := by rfl

/-- A semigroup `S` is `R^*`-simple if `GreenRStar a b` holds for all `a, b : S`. -/
def IsRStarSimple (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, GreenRStar a b

lemma isRStarSimple_def (S : Type*) [Semigroup S] :
    IsRStarSimple S = ∀ a b : S, GreenRStar a b := by rfl

@[simp] theorem isRStarSimple_iff {S : Type*} [Semigroup S] :
    IsRStarSimple S ↔ ∀ a b : S, GreenRStar a b := by rfl

theorem isRStarSimple_iff_isLStarSimple_op {S : Type*} [Semigroup S] :
    IsRStarSimple S ↔ IsLStarSimple Sᵐᵒᵖ := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rw [← MulOpposite.op_unop a, ← MulOpposite.op_unop b, greenLStar_op_iff_greenRStar]
    exact h a.unop b.unop
  · exact greenLStar_op_iff_greenRStar.mp (h (MulOpposite.op a) (MulOpposite.op b))

theorem isLStarSimple_of_isLeftSimple {S : Type*} [Semigroup S] (hL : ∀ a b : S, GreenL a b) :
    IsLStarSimple S := fun a b ↦ GreenL.greenLStar (hL a b)

theorem isRStarSimple_of_isRightSimple {S : Type*} [Semigroup S] (hR : ∀ a b : S, GreenR a b) :
    IsRStarSimple S := fun a b ↦ (hR a b).greenRStar

theorem isLStarSimple_of_group (G : Type*) [Group G] : IsLStarSimple G :=
  isLStarSimple_of_isLeftSimple fun a b ↦ (Semigroup.Group.greenH a b).greenL

theorem isRStarSimple_of_group (G : Type*) [Group G] : IsRStarSimple G :=
  isRStarSimple_of_isRightSimple fun a b ↦ (Semigroup.Group.greenH a b).greenR

private def leftRegEnd {S : Type*} [Semigroup S] :
    WithOne S →* Function.End (WithOne S) where
  toFun u x := u * x
  map_one' := funext fun x ↦ one_mul x
  map_mul' u v := funext fun x ↦ mul_assoc u v x

private lemma leftRegEnd_coe_injective {S : Type*} [Semigroup S] :
    Function.Injective (fun s : S ↦ leftRegEnd (s : WithOne S)) := fun a b h ↦ by
  have h1 := congrFun h 1
  change (a : WithOne S) * 1 = (b : WithOne S) * 1 at h1
  rw [mul_one, mul_one] at h1
  exact WithOne.coe_inj.mp h1

private noncomputable def leftFactorEnd {S : Type*} [Semigroup S] (u v : S) :
    Function.End (WithOne S) := by
  classical
  exact fun z ↦
    if hz : ∃ x : WithOne S, (v : WithOne S) * x = z then
      (u : WithOne S) * Classical.choose hz
    else z

private lemma leftFactorEnd_mul {S : Type*} [Semigroup S] {u v : S} (h : GreenLStar u v) :
    leftFactorEnd u v * leftRegEnd (v : WithOne S) = leftRegEnd (u : WithOne S) := by
  classical
  apply funext
  intro x
  have hx : ∃ x' : WithOne S, (v : WithOne S) * x' = (v : WithOne S) * x := ⟨x, rfl⟩
  change (if hz : ∃ x' : WithOne S, (v : WithOne S) * x' = (v : WithOne S) * x then
    (u : WithOne S) * Classical.choose hz else (v : WithOne S) * x) = (u : WithOne S) * x
  simp only [hx, ↓reduceDIte]
  exact (h (Classical.choose hx) x).mpr (Classical.choose_spec hx)

private lemma leftRegEnd_uSeq_factor {S : Type*} [Semigroup S] (hS : IsLStarSimple S)
    {V : Set S} {n : ℕ} {a b : S} (h : USeq (V ×ˢ V) n a b) :
    ∃ l : List (V × V), l.length = n ∧
      leftRegEnd (a : WithOne S) =
        (l.map (fun p ↦ leftFactorEnd p.1.1 p.2.1)).prod *
          leftRegEnd (b : WithOne S) := by
  induction h with
  | refl _ => exact ⟨[], rfl, (one_mul _).symm⟩
  | step hs _ ih =>
    obtain ⟨u, v, s, huv, ha, hc⟩ := uSeqStep_iff.mp hs
    have huV : u ∈ V := huv.elim And.left And.right
    have hvV : v ∈ V := huv.elim And.right And.left
    obtain ⟨l, hl_len, hl_eq⟩ := ih
    refine ⟨(⟨u, huV⟩, ⟨v, hvV⟩) :: l, by simp [hl_len], ?_⟩
    have hrm_a : leftRegEnd (WithOne.coe (rmulOne u s)) =
        leftRegEnd (u : WithOne S) * leftRegEnd s := by
      rw [coe_rmulOne, map_mul]
    have hrm_c : leftRegEnd (WithOne.coe (rmulOne v s)) =
        leftRegEnd (v : WithOne S) * leftRegEnd s := by
      rw [coe_rmulOne, map_mul]
    rw [← ha, hrm_a, ← leftFactorEnd_mul (hS u v), mul_assoc, ← hrm_c, hc, hl_eq]
    simp [List.prod_cons, mul_assoc]

/-- An `L^*`-simple semigroup `S` is countable iff `ω_S^r` is countably generated. -/
theorem countable_iff_isRightUniversalCG_of_isLStarSimple {S : Type*} [Semigroup S]
    (hS : IsLStarSimple S) : Countable S ↔ IsRightUniversalCG S := by
  rw [isRightUniversalCG_iff]
  refine ⟨fun _ ↦ ⟨Set.univ, Set.countable_univ, isRightUniversalGen_iff.mpr fun a b ↦
    ⟨1, USeq.single (uSeqStep_iff.mpr ⟨a, b, 1, Or.inl trivial,
      rmulOne_one a, rmulOne_one b⟩)⟩⟩, ?_⟩
  rintro ⟨U, hcnt, hgen⟩
  rcases isEmpty_or_nonempty S with _ | ⟨⟨b⟩⟩
  · infer_instance
  · let V : Set S := supportSet U
    have hVcnt : V.Countable := by
      refine (hcnt.image Prod.fst |>.union (hcnt.image Prod.snd)).mono ?_
      intro v hv
      rcases mem_supportSet_iff.mp hv with ⟨u, h | h⟩
      · exact Or.inr ⟨(u, v), h, rfl⟩
      · exact Or.inl ⟨(v, u), h, rfl⟩
    have : Countable V := hVcnt.to_subtype
    let evalWord : List (V × V) → Function.End (WithOne S) :=
      fun l ↦ (l.map (fun p ↦ leftFactorEnd p.1.1 p.2.1)).prod *
        leftRegEnd (b : WithOne S)
    have hrange : ∀ a : S, ∃ l : List (V × V), evalWord l = leftRegEnd (a : WithOne S) := by
      intro a
      obtain ⟨n, hn⟩ := isRightUniversalGen_iff.mp hgen a b
      have hnV : USeq (V ×ˢ V) n a b :=
        hn.mono fun ⟨x, y⟩ hxy ↦
          ⟨mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩, mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩⟩
      obtain ⟨l, _, hl⟩ := leftRegEnd_uSeq_factor hS hnV
      exact ⟨l, hl.symm⟩
    let g : S → List (V × V) := fun a ↦ Classical.choose (hrange a)
    have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ by
      have h1 := Classical.choose_spec (hrange a₁)
      have h2 := Classical.choose_spec (hrange a₂)
      exact leftRegEnd_coe_injective (h1.symm.trans ((congrArg evalWord h).trans h2))
    exact hg_inj.countable

/-- If `S` is `L^*`-simple and `ω_S^r` is finitely generated, then `S` is countable. -/
theorem countable_of_isLStarSimple_isRightUniversalFG {S : Type*} [Semigroup S]
    (hS : IsLStarSimple S) (hFG : IsRightUniversalFG S) : Countable S := by
  obtain ⟨U, hfin, hgen⟩ := isRightUniversalFG_iff.mp hFG
  exact (countable_iff_isRightUniversalCG_of_isLStarSimple hS).mpr
    (isRightUniversalCG_iff.mpr ⟨U, hfin.countable, hgen⟩)

/-- An `L^*`-simple semigroup `S` has finite right diameter iff `S` is finite. -/
theorem finite_iff_rightDiameter_lt_top_of_isLStarSimple {S : Type*} [Semigroup S]
    (hS : IsLStarSimple S) : Finite S ↔ rightDiameter S < ⊤ := by
  refine ⟨fun _ ↦ rightDiameter_le_one_of_finite.trans_lt (ENat.natCast_lt_top 1), fun hlt ↦ ?_⟩
  rcases isEmpty_or_nonempty S with _ | ⟨⟨b⟩⟩
  · infer_instance
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨U, hfin, _, hle⟩ := rightDiameter_le_nat_iff.mp hk.symm.le
    let V : Set S := supportSet U
    have hVfin : V.Finite := supportSet_finite hfin
    have : Finite V := hVfin.to_subtype
    let evalVec : (Σ m : Fin (k + 1), (Fin m.1 → V × V)) → Function.End (WithOne S) :=
      fun ⟨m, v⟩ ↦ ((List.ofFn v).map (fun p ↦ leftFactorEnd p.1.1 p.2.1)).prod *
        leftRegEnd (b : WithOne S)
    have hrange : ∀ a : S,
        ∃ w : (Σ m : Fin (k + 1), (Fin m.1 → V × V)),
          evalVec w = leftRegEnd (a : WithOne S) := by
      intro a
      obtain ⟨n, hnk, hn⟩ := hle a b
      have hnV : USeq (V ×ˢ V) n a b :=
        hn.mono fun ⟨x, y⟩ hxy ↦
          ⟨mem_supportSet_iff.mpr ⟨y, Or.inr hxy⟩, mem_supportSet_iff.mpr ⟨x, Or.inl hxy⟩⟩
      obtain ⟨l, hlen, hl⟩ := leftRegEnd_uSeq_factor hS hnV
      let m : Fin (k + 1) := ⟨l.length, Nat.lt_succ_of_le (hlen ▸ hnk)⟩
      let v : Fin l.length → V × V := fun i ↦ l[i.1]
      refine ⟨⟨m, v⟩, ?_⟩
      dsimp only [evalVec, v]
      rw [List.ofFn_getElem]
      exact hl.symm
    let g : S → (Σ m : Fin (k + 1), (Fin m.1 → V × V)) := fun a ↦ Classical.choose (hrange a)
    have hg_inj : Function.Injective g := fun a₁ a₂ h ↦ by
      have h1 := Classical.choose_spec (hrange a₁)
      have h2 := Classical.choose_spec (hrange a₂)
      exact leftRegEnd_coe_injective (h1.symm.trans ((congrArg evalVec h).trans h2))
    exact Finite.of_injective g hg_inj

/-- For any finitely generated group `G`, the universal right congruence `ω_G^r` is finitely
generated. -/
theorem isRightUniversalFG_of_group_fg (G : Type*) [Group G] (hfg : Group.FG G) :
    IsRightUniversalFG G := by
  obtain ⟨S, hcl, hfin⟩ := Group.fg_iff.mp hfg
  let U : Set (G × G) := (fun s : G ↦ ((1 : G), s)) '' S
  refine isRightUniversalFG_iff.mpr ⟨U, hfin.image _, ?_⟩
  rw [isRightUniversalGen_def, RightCongruence.ext_iff]
  let H : Subgroup G :=
    { carrier := { g : G | rightCongen U 1 g }
      mul_mem' := by
        intro x y hx hy
        exact (rightCongen U).trans hy (by simpa using (rightCongen U).mul_right hx y)
      one_mem' := (rightCongen U).refl 1
      inv_mem' := by
        intro x hx
        have hinv := (rightCongen U).mul_right hx x⁻¹
        rw [one_mul, mul_inv_cancel] at hinv
        exact (rightCongen U).symm hinv }
  have hSH : S ≤ (H : Set G) := fun s hs ↦ mem_rightCongen_of ⟨s, hs, rfl⟩
  have htop : H = ⊤ := eq_top_iff.mpr (hcl ▸ (Subgroup.closure_le H).mpr hSH)
  intro a b
  have ha : a ∈ H := htop ▸ Subgroup.mem_top a
  have hb : b ∈ H := htop ▸ Subgroup.mem_top b
  exact ⟨fun _ ↦ (RightCongruence.universal_apply a b).mpr trivial,
    fun _ ↦ (rightCongen U).trans ((rightCongen U).symm ha) hb⟩

/-- Every finitely generated infinite group `G` has finitely generated `ω_G^r` and infinite right
diameter `D_r(G) = ⊤`. -/
theorem rightDiameter_eq_top_of_infinite_group (G : Type*) [Group G] [Infinite G]
    (hfg : Group.FG G) :
    IsRightUniversalFG G ∧ rightDiameter G = ⊤ := by
  refine ⟨isRightUniversalFG_of_group_fg G hfg, ?_⟩
  by_contra hne
  have hlt : rightDiameter G < ⊤ := lt_top_iff_ne_top.mpr hne
  have _ : Finite G :=
    (finite_iff_rightDiameter_lt_top_of_isLStarSimple (isLStarSimple_of_group G)).mpr hlt
  exact not_finite G

/-- An `R^*`-simple semigroup `S` is countable iff `ω_S^l` is countably generated. -/
theorem countable_iff_isLeftUniversalCG_of_isRStarSimple {S : Type*} [Semigroup S]
    (hS : IsRStarSimple S) : Countable S ↔ IsLeftUniversalCG S := by
  rw [isLeftUniversalCG_iff_op]
  exact Equiv.countable_iff (mulOpEquiv S).symm |>.symm.trans
    (countable_iff_isRightUniversalCG_of_isLStarSimple (isRStarSimple_iff_isLStarSimple_op.mp hS))

/-- If `S` is `R^*`-simple and `ω_S^l` is finitely generated, then `S` is countable. -/
theorem countable_of_isRStarSimple_isLeftUniversalFG {S : Type*} [Semigroup S]
    (hS : IsRStarSimple S) (hFG : IsLeftUniversalFG S) : Countable S := by
  obtain ⟨U, hfin, hgen⟩ := isLeftUniversalFG_iff.mp hFG
  exact (countable_iff_isLeftUniversalCG_of_isRStarSimple hS).mpr
    (isLeftUniversalCG_iff.mpr ⟨U, hfin.countable, hgen⟩)

/-- An `R^*`-simple semigroup `S` has finite left diameter iff `S` is finite. -/
theorem finite_iff_leftDiameter_lt_top_of_isRStarSimple {S : Type*} [Semigroup S]
    (hS : IsRStarSimple S) : Finite S ↔ leftDiameter S < ⊤ := by
  rw [leftDiameter_eq_rightDiameter_op]
  exact Equiv.finite_iff (mulOpEquiv S) |>.trans
    (finite_iff_rightDiameter_lt_top_of_isLStarSimple (isRStarSimple_iff_isLStarSimple_op.mp hS))

/-- For any finitely generated group `G`, the universal left congruence `ω_G^l` is finitely
generated. -/
theorem isLeftUniversalFG_of_group_fg (G : Type*) [Group G] (hfg : Group.FG G) :
    IsLeftUniversalFG G := by
  rw [isLeftUniversalFG_iff_op]
  let f : G →* Gᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op x⁻¹
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [mul_inv_rev, MulOpposite.op_mul] }
  have hf_surj : Function.Surjective f := fun y ↦ ⟨(y.unop)⁻¹, by simp [f]⟩
  exact isRightUniversalFG_of_group_fg Gᵐᵒᵖ (Group.fg_of_surjective hf_surj)

end LStarSimple

section DiagonalActs

/-- A subset `U ⊆ S × S` generates the diagonal right `S`-act `S × S` if every pair `(a, b)`
equals `(u *^1 s, v *^1 s)` for some `(u, v) ∈ U` and `s ∈ S^1`. -/
def IsDiagonalRightGen (S : Type*) [Semigroup S] (U : Set (S × S)) : Prop :=
  ∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧ ∃ s : WithOne S, rmulOne u s = a ∧ rmulOne v s = b

lemma isDiagonalRightGen_def (S : Type*) [Semigroup S] (U : Set (S × S)) :
    IsDiagonalRightGen S U =
      (∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧
        ∃ s : WithOne S, rmulOne u s = a ∧ rmulOne v s = b) := by rfl

@[simp] theorem isDiagonalRightGen_iff {S : Type*} [Semigroup S] {U : Set (S × S)} :
    IsDiagonalRightGen S U ↔
      ∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧
        ∃ s : WithOne S, rmulOne u s = a ∧ rmulOne v s = b := by rfl

/-- The diagonal right `S`-act is finitely generated. -/
def IsDiagonalRightFG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set (S × S), U.Finite ∧ IsDiagonalRightGen S U

lemma isDiagonalRightFG_def (S : Type*) [Semigroup S] :
    IsDiagonalRightFG S = (∃ U : Set (S × S), U.Finite ∧ IsDiagonalRightGen S U) := by rfl

@[simp] theorem isDiagonalRightFG_iff {S : Type*} [Semigroup S] :
    IsDiagonalRightFG S ↔ ∃ U : Set (S × S), U.Finite ∧ IsDiagonalRightGen S U := by rfl

/-- The diagonal right `S`-act is monogenic (generated by a single pair `(u, v)`). -/
def IsDiagonalRightMonogenic (S : Type*) [Semigroup S] : Prop :=
  ∃ u v : S, IsDiagonalRightGen S {(u, v)}

lemma isDiagonalRightMonogenic_def (S : Type*) [Semigroup S] :
    IsDiagonalRightMonogenic S = (∃ u v : S, IsDiagonalRightGen S {(u, v)}) := by rfl

@[simp] theorem isDiagonalRightMonogenic_iff {S : Type*} [Semigroup S] :
    IsDiagonalRightMonogenic S ↔ ∃ u v : S, IsDiagonalRightGen S {(u, v)} := by rfl

theorem IsDiagonalRightMonogenic.isDiagonalRightFG {S : Type*} [Semigroup S]
    (h : IsDiagonalRightMonogenic S) : IsDiagonalRightFG S :=
  let ⟨u, v, huv⟩ := h
  ⟨{(u, v)}, Set.finite_singleton (u, v), huv⟩

/-- A subset `U ⊆ S × S` generates the diagonal left `S`-act `S × S` if every pair `(a, b)`
equals `(s *^1 u, s *^1 v)` for some `(u, v) ∈ U` and `s ∈ S^1`. -/
def IsDiagonalLeftGen (S : Type*) [Semigroup S] (U : Set (S × S)) : Prop :=
  ∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧ ∃ s : WithOne S, lmulOne s u = a ∧ lmulOne s v = b

lemma isDiagonalLeftGen_def (S : Type*) [Semigroup S] (U : Set (S × S)) :
    IsDiagonalLeftGen S U =
      (∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧
        ∃ s : WithOne S, lmulOne s u = a ∧ lmulOne s v = b) := by rfl

@[simp] theorem isDiagonalLeftGen_iff {S : Type*} [Semigroup S] {U : Set (S × S)} :
    IsDiagonalLeftGen S U ↔
      ∀ a b : S, ∃ u v : S, (u, v) ∈ U ∧
        ∃ s : WithOne S, lmulOne s u = a ∧ lmulOne s v = b := by rfl

/-- The diagonal left `S`-act is finitely generated. -/
def IsDiagonalLeftFG (S : Type*) [Semigroup S] : Prop :=
  ∃ U : Set (S × S), U.Finite ∧ IsDiagonalLeftGen S U

lemma isDiagonalLeftFG_def (S : Type*) [Semigroup S] :
    IsDiagonalLeftFG S = (∃ U : Set (S × S), U.Finite ∧ IsDiagonalLeftGen S U) := by rfl

@[simp] theorem isDiagonalLeftFG_iff {S : Type*} [Semigroup S] :
    IsDiagonalLeftFG S ↔ ∃ U : Set (S × S), U.Finite ∧ IsDiagonalLeftGen S U := by rfl

/-- The diagonal left `S`-act is monogenic (generated by a single pair `(u, v)`). -/
def IsDiagonalLeftMonogenic (S : Type*) [Semigroup S] : Prop :=
  ∃ u v : S, IsDiagonalLeftGen S {(u, v)}

lemma isDiagonalLeftMonogenic_def (S : Type*) [Semigroup S] :
    IsDiagonalLeftMonogenic S = (∃ u v : S, IsDiagonalLeftGen S {(u, v)}) := by rfl

@[simp] theorem isDiagonalLeftMonogenic_iff {S : Type*} [Semigroup S] :
    IsDiagonalLeftMonogenic S ↔ ∃ u v : S, IsDiagonalLeftGen S {(u, v)} := by rfl

theorem IsDiagonalLeftMonogenic.isDiagonalLeftFG {S : Type*} [Semigroup S]
    (h : IsDiagonalLeftMonogenic S) : IsDiagonalLeftFG S :=
  let ⟨u, v, huv⟩ := h
  ⟨{(u, v)}, Set.finite_singleton (u, v), huv⟩

theorem isDiagonalLeftMonogenic_iff_op {S : Type*} [Semigroup S] :
    IsDiagonalLeftMonogenic S ↔ IsDiagonalRightMonogenic Sᵐᵒᵖ := by
  constructor
  · rintro ⟨u, v, hgen⟩
    refine ⟨MulOpposite.op u, MulOpposite.op v, fun a b ↦ ?_⟩
    obtain ⟨u', v', huv', s, ha, hb⟩ := hgen a.unop b.unop
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp huv').symm
    refine ⟨MulOpposite.op u, MulOpposite.op v, rfl, opWithOne s,
      MulOpposite.unop_injective ?_, MulOpposite.unop_injective ?_⟩
    · simpa [unop_rmulOne] using ha
    · simpa [unop_rmulOne] using hb
  · rintro ⟨u, v, hgen⟩
    refine ⟨u.unop, v.unop, fun a b ↦ ?_⟩
    obtain ⟨u', v', huv', s, ha, hb⟩ := hgen (MulOpposite.op a) (MulOpposite.op b)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp huv').symm
    refine ⟨u.unop, v.unop, rfl, unopWithOne s,
      MulOpposite.op_injective ?_, MulOpposite.op_injective ?_⟩
    · simpa [op_lmulOne] using ha
    · simpa [op_lmulOne] using hb

theorem isDiagonalLeftFG_iff_op {S : Type*} [Semigroup S] :
    IsDiagonalLeftFG S ↔ IsDiagonalRightFG Sᵐᵒᵖ := by
  constructor
  · rintro ⟨U, hfin, hgen⟩
    refine ⟨(fun p : S × S ↦ (MulOpposite.op p.1, MulOpposite.op p.2)) '' U, hfin.image _,
      fun a b ↦ ?_⟩
    obtain ⟨u, v, huv, s, ha, hb⟩ := hgen a.unop b.unop
    refine ⟨MulOpposite.op u, MulOpposite.op v, ⟨(u, v), huv, rfl⟩, opWithOne s,
      MulOpposite.unop_injective ?_, MulOpposite.unop_injective ?_⟩
    · simpa [unop_rmulOne] using ha
    · simpa [unop_rmulOne] using hb
  · rintro ⟨U, hfin, hgen⟩
    refine ⟨(fun p : Sᵐᵒᵖ × Sᵐᵒᵖ ↦ (p.1.unop, p.2.unop)) '' U, hfin.image _, fun a b ↦ ?_⟩
    obtain ⟨u, v, huv, s, ha, hb⟩ := hgen (MulOpposite.op a) (MulOpposite.op b)
    refine ⟨u.unop, v.unop, ⟨(u, v), huv, rfl⟩, unopWithOne s,
      MulOpposite.op_injective ?_, MulOpposite.op_injective ?_⟩
    · simpa [op_lmulOne] using ha
    · simpa [op_lmulOne] using hb

/-- For a non-trivial semigroup `S`, the diagonal right `S`-act is finitely generated iff `S` has
right diameter `1`. -/
theorem isDiagonalRightFG_iff_rightDiameter_eq_one {S : Type*} [Semigroup S] [Nontrivial S] :
    IsDiagonalRightFG S ↔ rightDiameter S = 1 := by
  constructor
  · rintro ⟨U, hfin, hgen⟩
    refine le_antisymm ?_ one_le_rightDiameter
    refine rightDiameter_le_nat_iff.mpr ⟨U, hfin, ?_, ?_⟩
    · refine isRightUniversalGen_iff.mpr fun a b ↦ ?_
      obtain ⟨u, v, huv, s, ha, hb⟩ := hgen a b
      exact ⟨1, USeq.single (uSeqStep_iff.mpr ⟨u, v, s, Or.inl huv, ha, hb⟩)⟩
    · intro a b
      obtain ⟨u, v, huv, s, ha, hb⟩ := hgen a b
      exact ⟨1, le_rfl, USeq.single (uSeqStep_iff.mpr ⟨u, v, s, Or.inl huv, ha, hb⟩)⟩
  · intro hD
    obtain ⟨U, hfin, _, hle⟩ := rightDiameter_le_nat_iff.mp (le_of_eq hD)
    refine ⟨supportSet U ×ˢ supportSet U, (supportSet_finite hfin).prod (supportSet_finite hfin),
      fun a b ↦ ?_⟩
    by_cases hab : a = b
    · subst hab
      obtain ⟨c, hac⟩ := exists_ne a
      obtain ⟨n, _, hn⟩ := hle a c
      cases hn with
      | refl => exact absurd rfl hac.symm
      | step hs _ =>
        obtain ⟨u, v, s, huv, ha, _⟩ := uSeqStep_iff.mp hs
        exact ⟨u, u, ⟨mem_supportSet_iff.mpr ⟨v, huv.symm⟩,
          mem_supportSet_iff.mpr ⟨v, huv.symm⟩⟩, s, ha, ha⟩
    · obtain ⟨n, hnk, hn⟩ := hle a b
      cases hn with
      | refl => exact absurd rfl hab
      | step hs ht =>
        cases ht with
        | refl =>
          obtain ⟨u, v, s, huv, ha, hb⟩ := uSeqStep_iff.mp hs
          exact ⟨u, v, ⟨mem_supportSet_iff.mpr ⟨v, huv.symm⟩,
            mem_supportSet_iff.mpr ⟨u, huv⟩⟩, s, ha, hb⟩
        | step _ _ => omega

/-- For a non-trivial semigroup `S`, the diagonal left `S`-act is finitely generated iff `S` has
left diameter `1`. -/
theorem isDiagonalLeftFG_iff_leftDiameter_eq_one {S : Type*} [Semigroup S] [Nontrivial S] :
    IsDiagonalLeftFG S ↔ leftDiameter S = 1 := by
  rw [isDiagonalLeftFG_iff_op, leftDiameter_eq_rightDiameter_op]
  exact isDiagonalRightFG_iff_rightDiameter_eq_one

/-- If the diagonal right `S`-act of a non-trivial semigroup `S` is monogenic, then `D_r(S) = 1`. -/
theorem rightDiameter_eq_one_of_isDiagonalRightMonogenic {S : Type*} [Semigroup S] [Nontrivial S]
    (h : IsDiagonalRightMonogenic S) : rightDiameter S = 1 :=
  isDiagonalRightFG_iff_rightDiameter_eq_one.mp h.isDiagonalRightFG

/-- If the diagonal left `S`-act of a non-trivial semigroup `S` is monogenic, then `D_l(S) = 1`. -/
theorem leftDiameter_eq_one_of_isDiagonalLeftMonogenic {S : Type*} [Semigroup S] [Nontrivial S]
    (h : IsDiagonalLeftMonogenic S) : leftDiameter S = 1 :=
  isDiagonalLeftFG_iff_leftDiameter_eq_one.mp h.isDiagonalLeftFG

/-- In a non-trivial monoid `M`, a single pair `(u, v)` generating `M × M = (u, v) * M` gives
`D_r(M) = 1`. -/
theorem rightDiameter_eq_one_of_monoid_pair {M : Type*} [Monoid M] [Nontrivial M] {u v : M}
    (h : ∀ a b : M, ∃ s : M, u * s = a ∧ v * s = b) :
    IsDiagonalRightMonogenic M ∧ rightDiameter M = 1 := by
  have hm : IsDiagonalRightMonogenic M :=
    ⟨u, v, fun a b ↦
      let ⟨s, ha, hb⟩ := h a b
      ⟨u, v, rfl, (s : WithOne M), (rmulOne_coe u s).trans ha, (rmulOne_coe v s).trans hb⟩⟩
  exact ⟨hm, rightDiameter_eq_one_of_isDiagonalRightMonogenic hm⟩

/-- In a non-trivial monoid `M`, a single pair `(u, v)` generating `M × M = M * (u, v)` gives
`D_l(M) = 1`. -/
theorem leftDiameter_eq_one_of_monoid_pair {M : Type*} [Monoid M] [Nontrivial M] {u v : M}
    (h : ∀ a b : M, ∃ s : M, s * u = a ∧ s * v = b) :
    IsDiagonalLeftMonogenic M ∧ leftDiameter M = 1 := by
  have hm : IsDiagonalLeftMonogenic M :=
    ⟨u, v, fun a b ↦
      let ⟨s, ha, hb⟩ := h a b
      ⟨u, v, rfl, (s : WithOne M), (lmulOne_coe s u).trans ha, (lmulOne_coe s v).trans hb⟩⟩
  exact ⟨hm, leftDiameter_eq_one_of_isDiagonalLeftMonogenic hm⟩

end DiagonalActs

end Papers.arxiv_2310_07655
