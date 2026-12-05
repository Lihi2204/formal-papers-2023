module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.ZMod.Basic

/-!
# Two-Point Constant Shifts and Even Group Shifts

This module formalizes two symbolic-dynamical constructions over groups used in the characterization
of locally finite groups via subshifts of finite type and sofic shifts under standard Lean axioms:
the two-point constant shift `twoPointSubshift` ($\mathbf{2}_H$) and the even $H$-shift `evenShift`
($S_{\mathrm{even}}$) in `SimpleGraph.mulCayley (S : Set H)`, together with non-SFTness on infinite
finitely generated groups and soficity via the odd-degree edge-selection SFT cover `evenCoverShift`.

## Main declarations

* `Papers.«arxiv-2304.07582».twoPointSubshift`,
  `Papers.«arxiv-2304.07582».natCard_twoPointSubshift`,
  `Papers.«arxiv-2304.07582».admissibleBlocks_twoPointSubshift_card`,
  `Papers.«arxiv-2304.07582».twoPointSubshift_isOfFiniteType`.
* `Papers.«arxiv-2304.07582».evenShift`, `Papers.«arxiv-2304.07582».not_evenShift_isOfFiniteType`,
  `Papers.«arxiv-2304.07582».evenCoverShift`, `Papers.«arxiv-2304.07582».evenShift_isSofic`,
  `Papers.«arxiv-2304.07582».evenCoverShift_isOfFiniteType`,
  `Papers.«arxiv-2304.07582».isFactorMap_evenCoverShift`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 4, line 763 (`\2_H`): `twoPointSubshift`, `natCard_twoPointSubshift`,
    `admissibleBlocks_twoPointSubshift_card`, `twoPointSubshift_isOfFiniteType`.
  - Section 4, lines 850--865 (`S_{\mathrm{even}}`): `evenShift`, `not_evenShift_isOfFiniteType`,
    `evenCoverShift`, `evenCoverShift_isOfFiniteType`, `isFactorMap_evenCoverShift`,
    `evenShift_isSofic`.

-/
public section
noncomputable section
namespace Papers.arxiv_2304_07582
open Set SymbolicDynamics SymbolicDynamics.FullShift
open scoped Pointwise
/-! ### 1. Two-point constant shift -/
section TwoPointSubshift
variable (H : Type*) [Group H]
/-- The two-point constant subshift on `H → Bool` of all-`false` and all-`true` configurations. -/
def twoPointSubshift : MulSubshift Bool H where
  carrier := {fun _ ↦ false, fun _ ↦ true}
  isClosed := (Set.toFinite _).isClosed
  mapsTo _ _ hx := hx.elim (fun h ↦ Or.inl (by rw [h]; rfl)) (fun h ↦ Or.inr (by rw [h]; rfl))
/-- Definitional expansion of `twoPointSubshift`. -/
theorem twoPointSubshift_def :
    (twoPointSubshift H : Set (H → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by rfl
/-- `twoPointSubshift H` is nonempty for every group `H`. -/
theorem twoPointSubshift_nonempty : (twoPointSubshift H : Set (H → Bool)).Nonempty := by
  rw [twoPointSubshift_def]; exact ⟨fun _ ↦ false, Or.inl rfl⟩
/-- `twoPointSubshift H` has cardinality `2` for every group `H`. -/
theorem natCard_twoPointSubshift : Nat.card (twoPointSubshift H) = 2 := by
  have hne : (fun _ : H ↦ false) ≠ (fun _ : H ↦ true) := fun h ↦ Bool.false_ne_true (congrFun h 1)
  change Nat.card (twoPointSubshift H : Set (H → Bool)) = 2
  rw [twoPointSubshift_def, Nat.card_coe_set_eq, Set.ncard_pair hne]
variable {H}
/-- A configuration belongs to `twoPointSubshift H` iff it is constantly `false` or `true`. -/
@[simp, grind =] theorem mem_twoPointSubshift_iff {x : H → Bool} :
    x ∈ twoPointSubshift H ↔ x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by rfl
/-- The admissible `F`-blocks of `twoPointSubshift H` are the two constant `F`-blocks. -/
theorem admissibleBlocks_twoPointSubshift (F : Finset H) :
    admissibleBlocks (twoPointSubshift H : Set (H → Bool)) F =
      {fun _ : F ↦ false, fun _ : F ↦ true} := by
  ext w; simp only [mem_admissibleBlocks_iff, SetLike.mem_coe, mem_twoPointSubshift_iff,
    mem_insert_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, hx, hw⟩ ↦ hx.elim (fun h ↦ Or.inl (hw ▸ h ▸ rfl)) (fun h ↦ Or.inr (hw ▸ h ▸ rfl)),
    fun hw ↦ hw.elim (fun h ↦ ⟨fun _ ↦ false, Or.inl rfl, h.symm⟩)
      (fun h ↦ ⟨fun _ ↦ true, Or.inr rfl, h.symm⟩)⟩
/-- On any nonempty `F : Finset H`, `twoPointSubshift H` has `2` admissible `F`-blocks. -/
theorem admissibleBlocks_twoPointSubshift_card {F : Finset H} (hF : F.Nonempty) :
    Nat.card (admissibleBlocks (twoPointSubshift H : Set (H → Bool)) F) = 2 := by
  obtain ⟨a, ha⟩ := hF; rw [admissibleBlocks_twoPointSubshift, Nat.card_coe_set_eq,
    Set.ncard_pair fun h ↦ Bool.false_ne_true (congrFun h ⟨a, ha⟩)]
/-- Over a nontrivial group `H`, `twoPointSubshift H` is a proper subshift. -/
theorem twoPointSubshift_lt_top [Nontrivial H] : twoPointSubshift H < ⊤ := by
  classical
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_; obtain ⟨a, ha⟩ := exists_ne (1 : H)
  rcases mem_twoPointSubshift_iff.mp (show (fun h : H ↦ decide (h = 1)) ∈ twoPointSubshift H from
    htop ▸ MulSubshift.mem_top _) with h0 | h1
  · exact Bool.false_ne_true (by simpa using (congrFun h0 1).symm)
  · exact Bool.false_ne_true (by simpa [ha] using congrFun h1 a)
/-- Over any finitely generated group `H`, `twoPointSubshift H` is a subshift of finite type. -/
theorem twoPointSubshift_isOfFiniteType [Group.FG H] : (twoPointSubshift H).IsOfFiniteType := by
  classical
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp ‹Group.FG H›; let S₀ : Finset H := hS_fin.toFinset
  have hS₀_gen : Subgroup.closure (S₀ : Set H) = ⊤ := by simpa [S₀] using hS_gen
  let W : Finset H := insert 1 S₀
  let F : Set (Pattern Bool H) := {p | p.support = W ∧ ∃ s ∈ S₀, p.config s ≠ p.config 1}
  refine MulSubshift.HasWindow.isOfFiniteType (W := W) ⟨F, fun p hp ↦ hp.1.subset, ?_⟩
  apply MulSubshift.ext; intro x; rw [mem_twoPointSubshift_iff, MulSubshift.mem_ofForbidden_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases hx with rfl | rfl <;> intro p ⟨hpW, s, hs, hne⟩ g hoc <;>
      exact hne ((hoc s (hpW ▸ Finset.mem_insert_of_mem hs)).symm.trans
        (hoc 1 (hpW ▸ Finset.mem_insert_self 1 S₀)))
  · have hstep : ∀ s ∈ S₀, ∀ g : H, x (g * s) = x g := fun s hs g ↦ by
      by_contra hne
      refine hx (Pattern.fromConfig (mulShift g x) W) ⟨Pattern.fromConfig_support _ _, s, hs, ?_⟩ g
        (Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp rfl)
      rw [Pattern.fromConfig_config_of_mem _ _ (Finset.mem_insert_of_mem hs),
        Pattern.fromConfig_config_of_mem _ _ (Finset.mem_insert_self 1 S₀)]
      simpa [mulShift_apply] using hne
    have hall : ∀ h : H, ∀ g : H, x (g * h) = x g := fun h ↦
      Subgroup.closure_induction (p := fun k _ ↦ ∀ g : H, x (g * k) = x g)
        (fun s hs g ↦ hstep s (Finset.mem_coe.mp hs) g) (fun g ↦ by simp)
        (fun a b _ _ ha hb g ↦ by rw [← mul_assoc, hb (g * a), ha g])
        (fun a _ ha g ↦ by simpa [mul_assoc] using (ha (g * a⁻¹)).symm)
        (hS₀_gen ▸ Subgroup.mem_top h)
    cases h1 : x 1 <;> [left; right] <;>
      exact funext fun h ↦ (by simpa using hall h 1 : x h = x 1).trans h1
end TwoPointSubshift

/-! ### 2. Cayley graph helpers and the even group shift -/
section EvenShiftDef
variable {H : Type*} [Group H]
private def mulLeftCayleyIso (s : Set H) (g : H) :
    SimpleGraph.mulCayley s ≃g SimpleGraph.mulCayley s where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right
private lemma mulCayley_neighbor_mem_set (S : Finset H) {u v : H}
    (hadj : (SimpleGraph.mulCayley (S : Set H)).Adj u v) :
    v ∈ (u * ·) '' (S : Set H) ∪ (fun s ↦ u * s⁻¹) '' (S : Set H) :=
  ((SimpleGraph.mulCayley_adj _ u v).mp hadj).2.elim
    (fun h1 ↦ Or.inl ⟨u⁻¹ * v, h1, mul_inv_cancel_left u v⟩)
    (fun h2 ↦ Or.inr ⟨v⁻¹ * u, h2, by simp [mul_inv_rev]⟩)
private lemma mulCayley_neighborSet_finite (S : Finset H) (u : H) :
    ((SimpleGraph.mulCayley (S : Set H)).neighborSet u).Finite :=
  ((S.finite_toSet.image (u * ·)).union (S.finite_toSet.image (fun s ↦ u * s⁻¹))).subset
    fun _ hv ↦ mulCayley_neighbor_mem_set S hv
private def induceMulShiftIso (S : Finset H) (g : H) (x : H → Bool) :
    ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | mulShift g x h = true}) ≃g
      ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}) where
  toFun u := ⟨g * u.1, u.2⟩
  invFun v := ⟨g⁻¹ * v.1, by change x (g * (g⁻¹ * v.1)) = true; rw [mul_inv_cancel_left]; exact v.2⟩
  left_inv u := Subtype.ext (inv_mul_cancel_left g u.1)
  right_inv v := Subtype.ext (mul_inv_cancel_left g v.1)
  map_rel_iff' := SimpleGraph.mulCayley_adj_mul_iff_right
omit [Group H] in
private lemma walk_lift_of_eq_on {Γ : SimpleGraph H} {x y : H → Bool} {U : Set H}
    (heq : ∀ h ∈ U, y h = x h) {u v : {h : H | x h = true}}
    (p : (Γ.induce {h : H | x h = true}).Walk u v) (hsupp : ∀ w ∈ p.support, w.1 ∈ U) :
    (Γ.induce {h : H | y h = true}).Reachable
      ⟨u.1, (heq u.1 (hsupp u p.start_mem_support)).trans u.2⟩
      ⟨v.1, (heq v.1 (hsupp v p.end_mem_support)).trans v.2⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a b c hadj q ih =>
    exact (show (Γ.induce {h : H | y h = true}).Adj
        ⟨a.1, (heq a.1 (hsupp a (by simp))).trans a.2⟩
        ⟨b.1, (heq b.1 (hsupp b (by simp))).trans b.2⟩ from hadj).reachable.trans
      (ih fun w hw ↦ hsupp w (by simp [hw]))
private lemma walk_stay_in_comp {S : Finset H} {x y : H → Bool}
    {C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent}
    {U : Finset H} (hnb : ∀ u ∈ C.supp, ∀ w, (SimpleGraph.mulCayley (S : Set H)).Adj u.1 w → w ∈ U)
    (hy : ∀ h ∈ U, y h = x h) {u v : {h : H | y h = true}}
    (p : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | y h = true}).Walk u v)
    (hu : ∃ hux : x u.1 = true, ⟨u.1, hux⟩ ∈ C.supp) :
    ∃ hvx : x v.1 = true, ⟨v.1, hvx⟩ ∈ C.supp := by
  induction p with
  | nil => exact hu
  | @cons a b c hadj q ih =>
    obtain ⟨hax, haC⟩ := hu
    exact ih ⟨(hy b.1 (hnb ⟨a.1, hax⟩ haC b.1 hadj)).symm.trans b.2,
      C.mem_supp_of_adj_mem_supp haC hadj⟩
variable (H) in
/-- The configuration set of `evenShift H S` is closed in `H → Bool`. -/
theorem isClosed_evenShift_carrier (S : Finset H) :
    IsClosed {x : H → Bool |
      ∀ C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent,
        C.supp.Finite → Even C.supp.ncard} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx; obtain ⟨C, hfin, hnotEven⟩ := hx
  let C_H : Finset H := (hfin.image Subtype.val).toFinset
  let U : Finset H := C_H ∪ C_H.biUnion fun v ↦ S.image (v * ·) ∪ S.image (fun s ↦ v * s⁻¹)
  refine ⟨cylinder U x, fun y hy ↦ ?_, isOpen_cylinder U x, fun _ _ ↦ rfl⟩
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_forall]
  have hCsub : ∀ u ∈ C.supp, u.1 ∈ U := fun u hu ↦
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨u, hu, rfl⟩)
  have hnb : ∀ u ∈ C.supp, ∀ w, (SimpleGraph.mulCayley (S : Set H)).Adj u.1 w → w ∈ U :=
    fun u hu w hadj ↦ Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
      ⟨u.1, (Set.Finite.mem_toFinset _).mpr ⟨u, hu, rfl⟩,
        (mulCayley_neighbor_mem_set S hadj).elim
          (fun ⟨s, hs, h⟩ ↦ h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
          (fun ⟨s, hs, h⟩ ↦ h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  let C' := ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | y h = true}).connectedComponentMk
    ⟨u₀.1, (hy u₀.1 (hCsub u₀ hu₀)).trans u₀.2⟩
  have himg : Subtype.val '' C'.supp = Subtype.val '' C.supp := by
    ext h; refine ⟨fun ⟨v, hv, hEq⟩ ↦ ?_, fun ⟨v, hv, hEq⟩ ↦ ?_⟩
    · obtain ⟨p⟩ := C'.reachable_of_mem_supp
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem hv
      obtain ⟨hvx, hvC⟩ := walk_stay_in_comp hnb hy p ⟨u₀.2, hu₀⟩; exact ⟨⟨v.1, hvx⟩, hvC, hEq⟩
    · obtain ⟨p⟩ := C.reachable_of_mem_supp hu₀ hv
      have hreach' := walk_lift_of_eq_on (U := (U : Set H))
        (fun a ha ↦ hy a (Finset.mem_coe.mp ha)) p fun w hw ↦ Finset.mem_coe.mpr (hCsub w <|
          (SimpleGraph.ConnectedComponent.mem_supp_iff C w).mpr
            ((SimpleGraph.ConnectedComponent.sound
              (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hw).symm).trans hu₀))
      exact ⟨⟨v.1, (hy v.1 (hCsub v hv)).trans v.2⟩,
        (SimpleGraph.ConnectedComponent.mem_supp_iff C' _).mpr
          (SimpleGraph.ConnectedComponent.sound hreach'.symm), hEq⟩
  exact ⟨C', (himg ▸ hfin.image Subtype.val).of_finite_image Subtype.val_injective.injOn, by
    rwa [← Set.ncard_image_of_injective C'.supp Subtype.val_injective, himg,
      Set.ncard_image_of_injective C.supp Subtype.val_injective]⟩
variable (H) in
/-- The **even `H`-shift** relative to `S : Finset H`: configurations `x : H → Bool` whose finite
connected components in `SimpleGraph.mulCayley (S : Set H)` all have even cardinality. -/
def evenShift (S : Finset H) : MulSubshift Bool H where
  carrier := {x : H → Bool |
    ∀ C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent,
      C.supp.Finite → Even C.supp.ncard}
  isClosed := isClosed_evenShift_carrier H S
  mapsTo g x hx C hfin := by
    let φ := induceMulShiftIso S g x; let e := SimpleGraph.ConnectedComponent.isoEquivSupp φ C
    have _ : Finite C.supp := hfin.to_subtype
    have _ : Finite (φ.connectedComponentEquiv C).supp := Finite.of_equiv C.supp e
    exact (show C.supp.ncard = (φ.connectedComponentEquiv C).supp.ncard by
      rw [SimpleGraph.ConnectedComponent.ncard_supp, SimpleGraph.ConnectedComponent.ncard_supp]
      exact Nat.card_congr e) ▸ hx (φ.connectedComponentEquiv C) (Set.toFinite _)
variable (H) in
/-- Definitional expansion of `evenShift`. -/
theorem evenShift_def (S : Finset H) :
    (evenShift H S : Set (H → Bool)) = {x : H → Bool |
      ∀ C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent,
        C.supp.Finite → Even C.supp.ncard} := by rfl
/-- Membership characterization of `evenShift H S`. -/
@[simp, grind =] theorem mem_evenShift_iff {S : Finset H} {x : H → Bool} :
    x ∈ evenShift H S ↔
      ∀ C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent,
        C.supp.Finite → Even C.supp.ncard := by rfl
variable (H) in
/-- The constantly `false` configuration belongs to `evenShift H S`. -/
theorem const_false_mem_evenShift (S : Finset H) : (fun _ : H ↦ false) ∈ evenShift H S := by
  rw [mem_evenShift_iff]; intro C _; obtain ⟨⟨_, h⟩, _⟩ := C.nonempty_supp; cases h
variable (H) in
/-- `evenShift H S` is nonempty for every group `H` and finite subset `S`. -/
theorem evenShift_nonempty (S : Finset H) : (evenShift H S : Set (H → Bool)).Nonempty :=
  ⟨fun _ ↦ false, const_false_mem_evenShift H S⟩
/-- Two finite subsets inducing the same Cayley graph define the same even shift. -/
theorem evenShift_eq_of_mulCayley_eq {S₁ S₂ : Finset H}
    (h : SimpleGraph.mulCayley (S₁ : Set H) = SimpleGraph.mulCayley (S₂ : Set H)) :
    evenShift H S₁ = evenShift H S₂ :=
  MulSubshift.ext fun _ ↦ by rw [mem_evenShift_iff, mem_evenShift_iff, h]
end EvenShiftDef

/-! ### 3. Failure of finite type for `evenShift` on infinite finitely generated groups -/
section EvenShiftNotSFT
variable {H : Type*} [Group H]
/-- If `S : Finset H` generates `H`, then `SimpleGraph.mulCayley (S : Set H)` is connected. -/
theorem mulCayley_connected_of_closure_eq_top {S : Finset H}
    (hS_gen : Subgroup.closure (S : Set H) = ⊤) :
    (SimpleGraph.mulCayley (S : Set H)).Connected := by
  classical
  set Γ := SimpleGraph.mulCayley (S : Set H)
  have h1 : ∀ h : H, Γ.Reachable 1 h := fun h ↦
    Subgroup.closure_induction (p := fun k _ ↦ Γ.Reachable 1 k)
      (fun s hs ↦ if hs1 : s = 1 then hs1 ▸ SimpleGraph.Reachable.rfl else
        ((SimpleGraph.mulCayley_adj _ 1 s).mpr
          ⟨Ne.symm hs1, Or.inl (by simpa using hs)⟩).reachable)
      SimpleGraph.Reachable.rfl
      (fun a b _ _ ha hb ↦ by
        have hab : Γ.Reachable (a * 1) (a * b) := hb.map (mulLeftCayleyIso (S : Set H) a).toHom
        rw [mul_one] at hab; exact ha.trans hab)
      (fun a _ ha ↦ by
        have ha' : Γ.Reachable (a⁻¹ * 1) (a⁻¹ * a) :=
          ha.map (mulLeftCayleyIso (S : Set H) a⁻¹).toHom
        simpa only [mul_one, inv_mul_cancel] using ha'.symm)
      (hS_gen ▸ Subgroup.mem_top h)
  exact ⟨fun u v ↦ (h1 u).symm.trans (h1 v)⟩
private lemma mulCayley_finite_dist_le (S : Finset H)
    (hconn : (SimpleGraph.mulCayley (S : Set H)).Connected) (r : ℕ) :
    {v : H | (SimpleGraph.mulCayley (S : Set H)).dist 1 v ≤ r}.Finite := by
  set Γ := SimpleGraph.mulCayley (S : Set H)
  induction r with
  | zero => exact (Set.finite_singleton (1 : H)).subset fun v hv ↦
      (hconn.dist_eq_zero_iff.mp (Nat.le_zero.mp hv)).symm
  | succ r ih =>
    refine (ih.union (ih.biUnion fun u _ ↦ mulCayley_neighborSet_finite S u)).subset fun v hv ↦ ?_
    change Γ.dist 1 v ≤ r + 1 at hv; by_cases hvr : Γ.dist 1 v ≤ r
    · exact Or.inl hvr
    · right; obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 v
      cases hq : p.reverse with
      | nil => have : p.length = 0 := by simp [← SimpleGraph.Walk.length_reverse, hq]
               omega
      | @cons _ u _ hadj q' =>
        have h1 := congrArg SimpleGraph.Walk.length hq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
        refine Set.mem_biUnion (show Γ.dist 1 u ≤ r from ?_) hadj.symm
        rw [SimpleGraph.dist_comm]; exact (by omega : q'.length = r) ▸ SimpleGraph.dist_le q'
omit [Group H] in
private lemma dist_getVert_le {Γ : SimpleGraph H} (hconn : Γ.Connected) {a b : H}
    (p : Γ.Walk a b) {i k : ℕ} (hik : i + k ≤ p.length) :
    Γ.dist (p.getVert i) (p.getVert (i + k)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (i := i + k) (by omega))
    calc Γ.dist (p.getVert i) (p.getVert (i + (k + 1)))
        ≤ Γ.dist (p.getVert i) (p.getVert (i + k)) +
          Γ.dist (p.getVert (i + k)) (p.getVert (i + k + 1)) := hconn.dist_triangle
      _ ≤ k + 1 := by rw [hstep]; exact Nat.add_le_add_right (ih (by omega)) 1
omit [Group H] in
private lemma dist_getVert_eq_sub {Γ : SimpleGraph H} (hconn : Γ.Connected) {a b : H}
    (p : Γ.Walk a b) (hp : p.length = Γ.dist a b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    Γ.dist (p.getVert i) (p.getVert j) = j - i := by
  have hle : Γ.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    simpa [Nat.add_sub_of_le hij] using dist_getVert_le hconn p (i := i) (k := j - i) (by omega)
  have h1 : Γ.dist a (p.getVert i) ≤ i := by
    simpa using dist_getVert_le hconn p (i := 0) (k := i) (by omega)
  have h2 : Γ.dist (p.getVert j) b ≤ p.length - j := by
    simpa [Nat.add_sub_of_le hj] using
      dist_getVert_le hconn p (i := j) (k := p.length - j) (by omega)
  have htri := hconn.dist_triangle.trans
    (Nat.add_le_add_right (hconn.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j))
      (Γ.dist (p.getVert j) b)); omega
private lemma indicator_geodesic_interval_mem_evenShift_iff [DecidableEq H] {S : Finset H}
    (hconn : (SimpleGraph.mulCayley (S : Set H)).Connected) {v : H}
    (p : (SimpleGraph.mulCayley (S : Set H)).Walk 1 v)
    (hp : p.length = (SimpleGraph.mulCayley (S : Set H)).dist 1 v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (fun h : H ↦ decide (h ∈ (Finset.Icc a b).image p.getVert)) ∈ evenShift H S ↔
      Even (b + 1 - a) := by
  let A : Finset H := (Finset.Icc a b).image p.getVert; let x : H → Bool := fun h ↦ decide (h ∈ A)
  have hset : {h : H | x h = true} = (A : Set H) := by ext h; simp [x]
  have hmem_Icc : ∀ k : ℕ, a ≤ k → k ≤ b → x (p.getVert k) = true := fun k ha hk ↦
    decide_eq_true (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨ha, hk⟩, rfl⟩)
  have hinj : Set.InjOn p.getVert (Finset.Icc a b : Set ℕ) := fun i hi j hj hij ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases le_total i j with hle | hle <;>
      (have hd := dist_getVert_eq_sub hconn p hp hle (by omega)
       rw [hij, SimpleGraph.dist_self] at hd; omega)
  have hcardA : A.card = b + 1 - a := by rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hreach_a : ∀ (k : ℕ) (hk : a + k ≤ b),
      ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).Reachable
        ⟨p.getVert a, hmem_Icc a le_rfl hab⟩
        ⟨p.getVert (a + k), hmem_Icc (a + k) (Nat.le_add_right a k) hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact SimpleGraph.Reachable.rfl
    | succ k ih =>
      exact fun hkb ↦ (ih (by omega)).trans (show ((SimpleGraph.mulCayley (S : Set H)).induce
          {h : H | x h = true}).Adj
          ⟨p.getVert (a + k), hmem_Icc (a + k) (Nat.le_add_right a k) (by omega)⟩
          ⟨p.getVert (a + k + 1), hmem_Icc (a + k + 1) (by omega) hkb⟩ from
        p.adj_getVert_succ (by omega)).reachable
  have hpre : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).Preconnected :=
    fun u w ↦ by
      obtain ⟨i, hi, hui⟩ := Finset.mem_image.mp (of_decide_eq_true u.2)
      obtain ⟨j, hj, hwj⟩ := Finset.mem_image.mp (of_decide_eq_true w.2)
      rw [Finset.mem_Icc] at hi hj
      obtain ⟨ki, rfl⟩ := Nat.exists_eq_add_of_le hi.1
      obtain ⟨kj, rfl⟩ := Nat.exists_eq_add_of_le hj.1
      rw [show u = ⟨p.getVert (a + ki), hmem_Icc _ hi.1 hi.2⟩ from Subtype.ext hui.symm,
        show w = ⟨p.getVert (a + kj), hmem_Icc _ hj.1 hj.2⟩ from Subtype.ext hwj.symm]
      exact (hreach_a ki hi.2).symm.trans (hreach_a kj hj.2)
  have hcard_comp : ∀ C : ((SimpleGraph.mulCayley (S : Set H)).induce
      {h : H | x h = true}).ConnectedComponent, C.supp.Finite ∧ C.supp.ncard = b + 1 - a :=
    fun C ↦ by
      have hsupp : C.supp = Set.univ := Set.eq_univ_of_forall fun u ↦ by
        obtain ⟨w, rfl⟩ := C.exists_rep
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.sound (hpre u w))
      have _ : Finite {h : H | x h = true} := hset ▸ A.finite_toSet.to_subtype
      exact ⟨hsupp ▸ Set.finite_univ, by
        rw [hsupp, Set.ncard_univ, Nat.card_coe_set_eq, hset, Set.ncard_coe_finset, hcardA]⟩
  rw [mem_evenShift_iff]; refine ⟨fun hx ↦ ?_, fun heven C _ ↦ (hcard_comp C).2 ▸ heven⟩
  let C₀ := ((SimpleGraph.mulCayley (S : Set H)).induce
    {h : H | x h = true}).connectedComponentMk ⟨p.getVert a, hmem_Icc a le_rfl hab⟩
  exact (hcard_comp C₀).2 ▸ hx C₀ (hcard_comp C₀).1
/-- If `H` is an infinite group generated by `S : Finset H`, then `evenShift H S` is not an SFT. -/
theorem not_evenShift_isOfFiniteType [Infinite H] {S : Finset H}
    (hS_gen : Subgroup.closure (S : Set H) = ⊤) : ¬ (evenShift H S).IsOfFiniteType := by
  classical
  intro hsft; obtain ⟨W, F, hFW, hXF⟩ := hsft.exists_hasWindow
  set Γ := SimpleGraph.mulCayley (S : Set H)
  have hconn : Γ.Connected := mulCayley_connected_of_closure_eq_top hS_gen
  let M : ℕ := W.sup (fun w ↦ Γ.dist 1 w); let L : ℕ := 2 * (M + 1)
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (mulCayley_finite_dist_le S hconn L).toFinset
  have hLle : L ≤ Γ.dist 1 v := le_of_not_ge (by simpa using hv)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 v; have hLp : L ≤ p.length := hp.symm ▸ hLle
  let x : H → Bool := fun h ↦ decide (h ∈ (Finset.Icc 0 L).image p.getVert)
  have hx_not : x ∉ evenShift H S := by
    rw [indicator_geodesic_interval_mem_evenShift_iff hconn p hp (Nat.zero_le L) hLp]
    simp only [Nat.sub_zero, L]; exact Nat.not_even_iff_odd.mpr ⟨M + 1, rfl⟩
  refine hx_not (hXF ▸ MulSubshift.mem_ofForbidden_iff.mpr fun q hq g hoc ↦ ?_)
  have hnot_both : ¬ ((∃ w₁ ∈ W, g * w₁ = p.getVert 0) ∧ (∃ w₂ ∈ W, g * w₂ = p.getVert L)) := by
    rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
    have hd0L : Γ.dist (p.getVert 0) (p.getVert L) = L := by
      simpa using dist_getVert_eq_sub hconn p hp (Nat.zero_le L) hLp
    have hdw : Γ.dist (g * w₁) (g * w₂) = Γ.dist w₁ w₂ :=
      (mulLeftCayleyIso (S : Set H) g).dist_eq w₁ w₂
    have hw1M : Γ.dist 1 w₁ ≤ M := Finset.le_sup (f := fun w ↦ Γ.dist 1 w) hw₁
    have hw2M : Γ.dist 1 w₂ ≤ M := Finset.le_sup (f := fun w ↦ Γ.dist 1 w) hw₂
    have htri : Γ.dist w₁ w₂ ≤ Γ.dist w₁ 1 + Γ.dist 1 w₂ := hconn.dist_triangle
    rw [SimpleGraph.dist_comm (u := w₁) (v := 1)] at htri; rw [← h1, ← h2, hdw] at hd0L; omega
  have hdrop : ∀ a b : ℕ, a ≤ b → b ≤ L → Even (b + 1 - a) →
      (∀ w ∈ W, g * w ∈ (Finset.Icc a b).image p.getVert ↔
        g * w ∈ (Finset.Icc 0 L).image p.getVert) → False := fun a b hab hb hev hiff ↦ by
    let y : H → Bool := fun h ↦ decide (h ∈ (Finset.Icc a b).image p.getVert)
    have hy_mem : y ∈ evenShift H S :=
      (indicator_geodesic_interval_mem_evenShift_iff hconn p hp hab (hb.trans hLp)).mpr hev
    rw [hXF, MulSubshift.mem_ofForbidden_iff] at hy_mem
    refine hy_mem q hq g (Pattern.mulOccursInAt_iff.mpr fun w hw ↦ ?_)
    rw [show y (g * w) = x (g * w) by simp only [y, x, hiff w (hFW q hq hw)],
      Pattern.mulOccursInAt_iff.mp hoc w hw]
  by_cases h0 : ∃ w₁ ∈ W, g * w₁ = p.getVert 0
  · refine hdrop 0 (L - 1) (Nat.zero_le _) (by omega) ⟨M + 1, by omega⟩ fun w hw ↦ ?_
    have hneL : g * w ≠ p.getVert L := fun hEq ↦ hnot_both ⟨h0, ⟨w, hw, hEq⟩⟩
    simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, ⟨hi.1, by omega⟩, hEq⟩, fun ⟨i, hi, hEq⟩ ↦ ⟨i, ⟨hi.1, by
      have : i ≠ L := fun hL ↦ hneL (hEq.symm.trans (congrArg p.getVert hL)); omega⟩, hEq⟩⟩
  · refine hdrop 1 L (by omega) le_rfl ⟨M + 1, by omega⟩ fun w hw ↦ ?_
    have hne0 : g * w ≠ p.getVert 0 := fun hEq ↦ h0 ⟨w, hw, hEq⟩
    simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨i, ⟨by omega, hi.2⟩, hEq⟩, fun ⟨i, hi, hEq⟩ ↦ ⟨i, ⟨by
      have : i ≠ 0 := fun h0' ↦ hne0 (hEq.symm.trans (congrArg p.getVert h0')); omega, hi.2⟩, hEq⟩⟩
end EvenShiftNotSFT

/-! ### 4. Explicit SFT cover and soficity of `evenShift` -/
section EvenShiftSofic
variable {H : Type*} [Group H]
private def invS {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (s : S) : S := ⟨s.1⁻¹, hS_symm s.1 s.2⟩
private lemma invS_invS {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (s : S) :
    invS hS_symm (invS hS_symm s) = s := Subtype.ext (inv_inv s.1)
private def degOf {S : Finset H} (f : S → Bool) : ℕ :=
  (Finset.univ.filter fun s : S ↦ f s = true).card
/-- Local odd-degree edge-matching condition at `g` for `evenCoverShift`. -/
def EvenCoverLocalOk (S : Finset H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (b : H → Bool × (S → Bool)) (g : H) : Prop :=
  ((b g).1 = false → ∀ s : S, (b g).2 s = false) ∧
  ((b g).1 = true → Odd (Finset.univ.filter fun s : S ↦ (b g).2 s = true).card) ∧
  (∀ s : S, (b g).2 s = (b (g * s.1)).2 ⟨s.1⁻¹, hS_symm s.1 s.2⟩)
/-- Definitional expansion of `EvenCoverLocalOk`. -/
theorem evenCoverLocalOk_def (S : Finset H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (b : H → Bool × (S → Bool)) (g : H) : EvenCoverLocalOk S hS_symm b g =
      (((b g).1 = false → ∀ s : S, (b g).2 s = false) ∧
      ((b g).1 = true → Odd (Finset.univ.filter fun s : S ↦ (b g).2 s = true).card) ∧
      (∀ s : S, (b g).2 s = (b (g * s.1)).2 ⟨s.1⁻¹, hS_symm s.1 s.2⟩)) := by rfl
/-- Logical characterization of `EvenCoverLocalOk`. -/
@[simp, grind =] theorem evenCoverLocalOk_iff {S : Finset H} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {b : H → Bool × (S → Bool)} {g : H} : EvenCoverLocalOk S hS_symm b g ↔
      ((b g).1 = false → ∀ s : S, (b g).2 s = false) ∧
      ((b g).1 = true → Odd (Finset.univ.filter fun s : S ↦ (b g).2 s = true).card) ∧
      (∀ s : S, (b g).2 s = (b (g * s.1)).2 ⟨s.1⁻¹, hS_symm s.1 s.2⟩) := by rfl
private lemma evenCoverLocalOk_congr {S : Finset H} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {b₁ b₂ : H → Bool × (S → Bool)} {g₁ g₂ : H}
    (h1 : b₁ g₁ = b₂ g₂) (hs : ∀ s : S, b₁ (g₁ * s.1) = b₂ (g₂ * s.1)) :
    EvenCoverLocalOk S hS_symm b₁ g₁ ↔ EvenCoverLocalOk S hS_symm b₂ g₂ := by
  simp only [evenCoverLocalOk_def, h1, hs]
variable (H) in
/-- The explicit odd-degree edge-selection SFT cover of `evenShift H S` over `Bool × (S → Bool)`. -/
def evenCoverShift (S : Finset H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    MulSubshift (Bool × (S → Bool)) H :=
  have _ : DecidableEq H := Classical.decEq H
  MulSubshift.ofForbidden {p | p.support = insert 1 S ∧ ¬ EvenCoverLocalOk S hS_symm p.config 1}
variable (H) in
/-- Definitional expansion of `evenCoverShift`. -/
theorem evenCoverShift_def (S : Finset H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    evenCoverShift H S hS_symm = have _ : DecidableEq H := Classical.decEq H
      MulSubshift.ofForbidden
        {p | p.support = insert 1 S ∧ ¬ EvenCoverLocalOk S hS_symm p.config 1} := by rfl
/-- Membership characterization of `evenCoverShift H S hS_symm`. -/
@[simp, grind =] theorem mem_evenCoverShift_iff {S : Finset H} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    {b : H → Bool × (S → Bool)} :
    b ∈ evenCoverShift H S hS_symm ↔ ∀ g : H, EvenCoverLocalOk S hS_symm b g := by
  classical
  rw [evenCoverShift_def, MulSubshift.mem_ofForbidden_iff]
  refine ⟨fun hb g ↦ ?_, fun hb p ⟨hpW, hpnot⟩ g hoc ↦ hpnot ?_⟩
  · by_contra hnot
    let W : Finset H := @insert H (Finset H) (@Finset.instInsert H (Classical.decEq H)) 1 S
    let p : Pattern (Bool × (S → Bool)) H := Pattern.fromConfig (mulShift g b) W
    have h1 : b g = p.config 1 := by
      rw [Pattern.fromConfig_config_of_mem _ _ (Finset.mem_insert_self 1 S), mulShift_apply,
        mul_one]
    have hs : ∀ s : S, b (g * s.1) = p.config (1 * s.1) := fun s ↦ by
      rw [one_mul, Pattern.fromConfig_config_of_mem _ _ (Finset.mem_insert_of_mem s.2),
        mulShift_apply]
    exact hb p ⟨Pattern.fromConfig_support _ _, fun hok ↦ hnot ((evenCoverLocalOk_congr h1 hs).mpr
      hok)⟩ g (Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp rfl)
  · exact (evenCoverLocalOk_congr (by simpa using hoc 1 (hpW ▸ Finset.mem_insert_self 1 S))
      fun s ↦ by rw [one_mul]; exact hoc s.1 (hpW ▸ Finset.mem_insert_of_mem s.2)).mp (hb g)
/-- `evenCoverShift H S hS_symm` is a subshift of finite type. -/
theorem evenCoverShift_isOfFiniteType (S : Finset H) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    (evenCoverShift H S hS_symm).IsOfFiniteType := by
  let _ : DecidableEq H := Classical.decEq H
  exact (show (evenCoverShift H S hS_symm).HasWindow (insert 1 S) from
    ⟨{p | p.support = insert 1 S ∧ ¬ EvenCoverLocalOk S hS_symm p.config 1},
      fun _ hp ↦ hp.1.subset, evenCoverShift_def H S hS_symm⟩).isOfFiniteType
/-- For a finite symmetric subset `S : Finset H` not containing `1`, Cayley adjacency holds iff
`v = u * s` for some `s ∈ S`. -/
theorem mulCayley_adj_iff_exists_mem {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_one : (1 : H) ∉ S) {u v : H} :
    (SimpleGraph.mulCayley (S : Set H)).Adj u v ↔ ∃ s : S, u * s.1 = v := by
  rw [SimpleGraph.mulCayley_adj]; refine ⟨?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · rintro ⟨_, h1 | h2⟩
    · exact ⟨⟨u⁻¹ * v, Finset.mem_coe.mp h1⟩, mul_inv_cancel_left u v⟩
    · exact ⟨⟨u⁻¹ * v, by simpa [mul_inv_rev] using hS_symm (v⁻¹ * u) (Finset.mem_coe.mp h2)⟩,
        mul_inv_cancel_left u v⟩
  · subst hs; exact ⟨fun h ↦ hS_one ((mul_left_cancel (show u * 1 = u * s.1 by
      simpa using h)).symm ▸ s.2), Or.inl (by simp)⟩
/-- Soundness of the `1`-block projection from `evenCoverShift H S hS_symm` to `evenShift H S`. -/
theorem oneBlockCode_fst_mem_evenShift {S : Finset H} {hS_symm : ∀ s ∈ S, s⁻¹ ∈ S}
    (hS_one : (1 : H) ∉ S) {b : H → Bool × (S → Bool)} (hb : b ∈ evenCoverShift H S hS_symm) :
    oneBlockCode Prod.fst b ∈ evenShift H S := by
  classical
  have hloc := mem_evenCoverShift_iff.mp hb; rw [mem_evenShift_iff]; intro C hfin
  let Cfin : Finset {h : H | oneBlockCode Prod.fst b h = true} := hfin.toFinset
  rw [Set.ncard_eq_toFinset_card C.supp hfin]
  let E : Finset ({h : H | oneBlockCode Prod.fst b h = true} × S) :=
    (Cfin ×ˢ Finset.univ).filter fun p ↦ (b p.1.1).2 p.2 = true
  have hnext_true : ∀ p ∈ E, (b (p.1.1 * p.2.1)).1 = true := fun p hp ↦ by
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hsym := (hloc p.1.1).2.2 p.2; rw [hp.2] at hsym
    by_contra h0; rw [Bool.not_eq_true] at h0
    exact Bool.false_ne_true (hsym.trans ((hloc _).1 h0 (invS hS_symm p.2))).symm
  have hE_zmod : (E.card : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
    refine Finset.sum_involution
      (fun p hp ↦ (⟨p.1.1 * p.2.1, hnext_true p hp⟩, invS hS_symm p.2))
      (fun _ _ ↦ by decide) (fun p _ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ by ext <;> simp [invS])
    · have hfst := congrArg (fun q : {h : H | oneBlockCode Prod.fst b h = true} × S ↦ q.1.1) heq
      exact hS_one ((mul_left_cancel (show p.1.1 * p.2.1 = p.1.1 * 1 by simpa using hfst)) ▸ p.2.2)
    · have hp_mem := hp
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
      have hadj : ((SimpleGraph.mulCayley (S : Set H)).induce
          {h : H | oneBlockCode Prod.fst b h = true}).Adj p.1
          ⟨p.1.1 * p.2.1, hnext_true p hp_mem⟩ :=
        (mulCayley_adj_iff_exists_mem hS_symm hS_one).mpr ⟨p.2, rfl⟩
      exact ⟨(Set.Finite.mem_toFinset hfin).mpr
        (C.mem_supp_of_adj_mem_supp ((Set.Finite.mem_toFinset hfin).mp hp.1) hadj),
        ((hloc p.1.1).2.2 p.2).symm.trans hp.2⟩
  rw [show E.card = ∑ v ∈ Cfin, degOf (b v.1).2 by
    simp only [E, degOf, Finset.card_filter, Finset.sum_product], Nat.cast_sum] at hE_zmod
  have h1 : ∀ v ∈ Cfin, ((degOf (b v.1).2 : ℕ) : ZMod 2) = 1 := fun v _ ↦ by
    obtain ⟨k, hk⟩ := (hloc v.1).2.1 v.2; dsimp only [degOf]
    rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hE_zmod
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff Cfin.card 2).mp hE_zmod)
omit [Group H] in
private lemma decide_odd_degOf_xor {S : Finset H} (f₁ f₂ : S → Bool) :
    decide (Odd (degOf fun s ↦ xor (f₁ s) (f₂ s))) =
      xor (decide (Odd (degOf f₁))) (decide (Odd (degOf f₂))) := by
  classical
  let A := Finset.univ.filter fun s ↦ f₁ s = true; let B := Finset.univ.filter fun s ↦ f₂ s = true
  have hsymm : (Finset.univ.filter fun s : S ↦ xor (f₁ s) (f₂ s) = true) = symmDiff A B := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, A, B]
    cases f₁ s <;> cases f₂ s <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
    (Finset.mem_sdiff.mp hs₂).2 (Finset.mem_sdiff.mp hs₁).1
  have hcard : (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [symmDiff_def, Finset.card_union_of_disjoint hdisj]
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at hB; omega
  change decide (Odd (Finset.univ.filter fun s : S ↦ xor (f₁ s) (f₂ s) = true).card) =
    xor (decide (Odd A.card)) (decide (Odd B.card))
  rw [hsymm]; cases h1 : decide (Odd A.card) <;> cases h2 : decide (Odd B.card) <;>
    simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, decide_eq_false_iff_not,
      decide_eq_true_eq, Nat.odd_iff] at h1 h2 ⊢ <;> omega
private lemma exists_edgeCfg_walk [DecidableEq H] {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_one : (1 : H) ∉ S) {x : H → Bool}
    (C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent)
    {u v : {h : H | x h = true}}
    (p : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).Walk u v)
    (huC : u ∈ C.supp) : ∃ e : H → S → Bool,
      (∀ w, (¬ ∃ hwx : x w = true, ⟨w, hwx⟩ ∈ C.supp) → ∀ s : S, e w s = false) ∧
      (∀ w (s : S), e w s = e (w * s.1) (invS hS_symm s)) ∧
      (∀ z : H, decide (Odd (degOf (e z))) = xor (decide (z = u.1)) (decide (z = v.1))) := by
  induction p with
  | nil => exact ⟨fun _ _ ↦ false, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun z ↦ by simp [show degOf (fun _ : S ↦ false) = 0 by simp [degOf]]⟩
  | @cons a b c hadj q ih =>
    have hbC : b ∈ C.supp := C.mem_supp_of_adj_mem_supp huC hadj
    obtain ⟨e₂, he₂_supp, he₂_symm, he₂_deg⟩ := ih hbC
    obtain ⟨s₀, hs₀⟩ := (mulCayley_adj_iff_exists_mem hS_symm hS_one).mp hadj
    have hs₀' : a.1 * s₀.1 = b.1 := hs₀
    have hab_ne : a.1 ≠ b.1 := fun h ↦ hS_one <|
      (mul_left_cancel (show a.1 * s₀.1 = a.1 * 1 by rw [hs₀', h, mul_one])) ▸ s₀.2
    let e₁ : H → S → Bool := fun w s ↦
      decide ((w = a.1 ∧ s = s₀) ∨ (w = b.1 ∧ s = invS hS_symm s₀))
    have he₁_supp : ∀ w, (¬ ∃ hwx : x w = true, ⟨w, hwx⟩ ∈ C.supp) → ∀ s : S, e₁ w s = false :=
      fun w hw _ ↦ decide_eq_false fun h ↦ h.elim
        (fun ⟨h1, _⟩ ↦ hw ⟨h1.symm ▸ a.2, by subst h1; exact huC⟩)
        (fun ⟨h1, _⟩ ↦ hw ⟨h1.symm ▸ b.2, by subst h1; exact hbC⟩)
    have he₁_symm : ∀ w (s : S), e₁ w s = e₁ (w * s.1) (invS hS_symm s) := fun w s ↦ by
      simp only [e₁, decide_eq_decide]; refine ⟨?_, ?_⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨hs₀', rfl⟩
        · exact Or.inl ⟨by rw [← hs₀']; simp [invS], invS_invS hS_symm s₀⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases (show s = invS hS_symm s₀ by rw [← invS_invS hS_symm s, h2]) with rfl
          exact Or.inr ⟨by rw [← hs₀', ← h1]; simp [invS], rfl⟩
        · rcases (show s = s₀ by simpa [invS_invS] using congrArg (invS hS_symm) h2) with rfl
          exact Or.inl ⟨mul_right_cancel (h1.trans hs₀'.symm), rfl⟩
    have he₁_deg : ∀ z : H, decide (Odd (degOf (e₁ z))) =
        xor (decide (z = a.1)) (decide (z = b.1)) := fun z ↦ by
      by_cases hza : z = a.1
      · subst hza; rw [degOf, show (Finset.univ.filter fun s : S ↦ e₁ a.1 s = true) = {s₀} by
          ext s; simp [e₁, hab_ne]]; simp [hab_ne]
      · by_cases hzb : z = b.1
        · subst hzb; rw [degOf, show (Finset.univ.filter fun s : S ↦ e₁ b.1 s = true) =
            {invS hS_symm s₀} by ext s; simp [e₁, Ne.symm hab_ne]]; simp [Ne.symm hab_ne]
        · rw [degOf, show (Finset.univ.filter fun s : S ↦ e₁ z s = true) = ∅ by
            ext s; simp [e₁, hza, hzb]]; simp [hza, hzb]
    refine ⟨fun w s ↦ xor (e₁ w s) (e₂ w s),
      fun w hw s ↦ by dsimp only; rw [he₁_supp w hw s, he₂_supp w hw s]; rfl,
      fun w s ↦ by dsimp only; rw [he₁_symm w s, he₂_symm w s], fun z ↦ by
        rw [decide_odd_degOf_xor, he₁_deg z, he₂_deg z]
        cases decide (z = a.1) <;> cases decide (z = b.1) <;> cases decide (z = c.1) <;> rfl⟩
private lemma exists_edgeCfg_even_finset {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_one : (1 : H) ∉ S) {x : H → Bool}
    (C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent)
    (F : Finset H) (hFC : ∀ z ∈ F, ∃ hzx : x z = true, ⟨z, hzx⟩ ∈ C.supp) (heven : Even F.card) :
    ∃ e : H → S → Bool,
      (∀ w, (¬ ∃ hwx : x w = true, ⟨w, hwx⟩ ∈ C.supp) → ∀ s : S, e w s = false) ∧
      (∀ w (s : S), e w s = e (w * s.1) (invS hS_symm s)) ∧
      (∀ z : H, Odd (degOf (e z)) ↔ z ∈ F) := by
  classical
  obtain ⟨n, hn⟩ := heven; induction n generalizing F with
  | zero => rcases Finset.card_eq_zero.mp hn with rfl; exact ⟨fun _ _ ↦ false, fun _ _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun z ↦ by simp [show degOf (fun _ : S ↦ false) = 0 by simp [degOf]]⟩
  | succ n ih =>
    obtain ⟨u, huF, v, hvF, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    let F' : Finset H := (F.erase u).erase v
    have hF'card : F'.card = n + n := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hvF⟩),
        Finset.card_erase_of_mem huF]; omega
    obtain ⟨e₁, he₁_supp, he₁_symm, he₁_deg⟩ :=
      ih F' (fun z hz ↦ hFC z (Finset.erase_subset u F (Finset.erase_subset v _ hz))) hF'card
    obtain ⟨hux, huC⟩ := hFC u huF; obtain ⟨hvx, hvC⟩ := hFC v hvF
    obtain ⟨p⟩ := C.reachable_of_mem_supp huC hvC
    obtain ⟨e₂, he₂_supp, he₂_symm, he₂_deg⟩ := exists_edgeCfg_walk hS_symm hS_one C p huC
    refine ⟨fun w s ↦ xor (e₁ w s) (e₂ w s),
      fun w hw s ↦ by dsimp only; rw [he₁_supp w hw s, he₂_supp w hw s]; rfl,
      fun w s ↦ by dsimp only; rw [he₁_symm w s, he₂_symm w s], fun z ↦ ?_⟩
    have h1 : decide (Odd (degOf (fun s ↦ xor (e₁ z s) (e₂ z s)))) =
        xor (decide (z ∈ F')) (xor (decide (z = u)) (decide (z = v))) := by
      rw [decide_odd_degOf_xor, he₂_deg z, decide_eq_decide.mpr (he₁_deg z)]
    have h2 : decide (z ∈ F) = xor (decide (z ∈ F')) (xor (decide (z = u)) (decide (z = v))) := by
      by_cases hzu : z = u; · subst hzu; simp [F', huF, huv]
      by_cases hzv : z = v; · subst hzv; simp [F', hvF, Ne.symm huv]
      simp [F', hzu, hzv]
    simpa using h1.trans h2.symm
private lemma exists_edgeCfg_component {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_one : (1 : H) ∉ S) {x : H → Bool} (hx : x ∈ evenShift H S)
    (C : ((SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}).ConnectedComponent) :
    ∃ e : H → S → Bool,
      (∀ w, (¬ ∃ hwx : x w = true, ⟨w, hwx⟩ ∈ C.supp) → ∀ s : S, e w s = false) ∧
      (∀ w (s : S), e w s = e (w * s.1) (invS hS_symm s)) ∧
      (∀ z : H, (∃ hzx : x z = true, ⟨z, hzx⟩ ∈ C.supp) → Odd (degOf (e z))) := by
  classical
  set V : Set H := {w : H | ∃ hwx : x w = true, ⟨w, hwx⟩ ∈ C.supp}
  have hVeq : V = Subtype.val '' C.supp := by
    ext w; simp [V, mem_image, exists_and_right, exists_eq_right]
  by_cases hfin : C.supp.Finite
  · have hVfin : V.Finite := hVeq ▸ hfin.image Subtype.val; let F : Finset H := hVfin.toFinset
    have hFcard : F.card = C.supp.ncard := by
      rw [← Set.ncard_eq_toFinset_card V hVfin, hVeq,
        Set.ncard_image_of_injective C.supp Subtype.val_injective]
    obtain ⟨e, hsupp, hsymm, hdeg⟩ := exists_edgeCfg_even_finset hS_symm hS_one C F
      (fun z hz ↦ (Set.Finite.mem_toFinset hVfin).mp hz) (hFcard ▸ hx C hfin)
    exact ⟨e, hsupp, hsymm, fun z hz ↦ (hdeg z).mpr ((Set.Finite.mem_toFinset hVfin).mpr hz)⟩
  · have hVinf : V.Infinite := fun hVfin ↦
      hfin ((hVeq ▸ hVfin).of_finite_image Subtype.val_injective.injOn)
    let K : Finset V → Set (H → S → Bool) := fun F ↦
      {e | ∀ w, w ∉ V → ∀ s : S, e w s = false} ∩
      ({e | ∀ w (s : S), e w s = e (w * s.1) (invS hS_symm s)} ∩
       {e | ∀ z ∈ F, Odd (degOf (e z.1))})
    have hK_closed : ∀ F : Finset V, IsClosed (K F) := fun F ↦ IsClosed.inter
      (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦
            isClosed_iInter fun s ↦
              isClosed_eq ((continuous_apply s).comp (continuous_apply w)) continuous_const)
      (IsClosed.inter
        (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun w ↦ isClosed_iInter fun s ↦
              isClosed_eq ((continuous_apply s).comp (continuous_apply w))
                ((continuous_apply (invS hS_symm s)).comp (continuous_apply (w * s.1))))
        (by rw [show {e : H → S → Bool | ∀ z ∈ F, Odd (degOf (e z.1))} =
              ⋂ z ∈ F, (fun e : H → S → Bool ↦ e z.1) ⁻¹' {f : S → Bool | Odd (degOf f)} by
              ext; simp]
            exact isClosed_biInter fun z _ ↦ (isClosed_discrete _).preimage (continuous_apply z.1)))
    have hK_nonempty : ∀ F : Finset V, (K F).Nonempty := fun F ↦ by
      let F_H : Finset H := F.image Subtype.val
      have hF_H : ∀ z ∈ F_H, ∃ hzx : x z = true, ⟨z, hzx⟩ ∈ C.supp := fun z hz ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz; exact u.2
      by_cases hev : Even F_H.card
      · obtain ⟨e, hsupp, hsymm, hdeg⟩ := exists_edgeCfg_even_finset hS_symm hS_one C F_H hF_H hev
        exact ⟨e, hsupp, hsymm, fun z hz ↦ (hdeg z.1).mpr (Finset.mem_image_of_mem _ hz)⟩
      · obtain ⟨w, hwV, hwF⟩ := hVinf.exists_notMem_finset F_H
        have hev' : Even (insert w F_H).card := by
          rwa [Finset.card_insert_of_notMem hwF, Nat.even_add_one]
        obtain ⟨e, hsupp, hsymm, hdeg⟩ := exists_edgeCfg_even_finset hS_symm hS_one C (insert w F_H)
          (fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hwV) (hF_H z)) hev'
        exact ⟨e, hsupp, hsymm, fun z hz ↦
          (hdeg z.1).mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))⟩
    have hK_dir : Directed (· ⊇ ·) K := fun F₁ F₂ ↦
      ⟨F₁ ∪ F₂, fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun z hz ↦ h3 z (Finset.mem_union_left _ hz)⟩,
        fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun z hz ↦ h3 z (Finset.mem_union_right _ hz)⟩⟩
    obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      K hK_dir hK_nonempty (fun F ↦ (hK_closed F).isCompact) hK_closed
    exact ⟨e, (mem_iInter.mp he ∅).1, (mem_iInter.mp he ∅).2.1, fun z hz ↦
      (mem_iInter.mp he {⟨z, hz⟩}).2.2 ⟨z, hz⟩ (Finset.mem_singleton_self _)⟩
/-- For a finite symmetric subset `S` not containing `1`, `oneBlockCode Prod.fst` is a factor map
from `evenCoverShift H S hS_symm` onto `evenShift H S`. -/
theorem isFactorMap_evenCoverShift {S : Finset H} (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_one : (1 : H) ∉ S) :
    (evenCoverShift H S hS_symm).IsFactorMap (evenShift H S)
      (fun b ↦ ⟨oneBlockCode Prod.fst b.1, oneBlockCode_fst_mem_evenShift hS_one b.2⟩) := by
  classical
  refine ⟨⟨((continuous_oneBlockCode_of_discrete Prod.fst).comp
      continuous_subtype_val).subtype_mk _,
    fun g b ↦ Subtype.ext (oneBlockCode_mulShift Prod.fst g b.1)⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  let Gx := (SimpleGraph.mulCayley (S : Set H)).induce {h : H | x h = true}
  choose compE hcompE_supp hcompE_symm hcompE_deg using
    fun C : Gx.ConnectedComponent ↦ exists_edgeCfg_component hS_symm hS_one hx C
  let f : H → S → Bool := fun g s ↦
    if hg : x g = true then compE (Gx.connectedComponentMk ⟨g, hg⟩) g s else false
  let b : H → Bool × (S → Bool) := fun g ↦ (x g, f g)
  refine ⟨⟨b, mem_evenCoverShift_iff.mpr fun g ↦ ⟨fun hgf s ↦ by
      change x g = false at hgf; simp [b, f, hgf], fun hgt ↦ ?_, fun s ↦ ?_⟩⟩,
    Subtype.ext (funext fun _ ↦ rfl)⟩
  · change x g = true at hgt
    rw [show (b g).2 = compE (Gx.connectedComponentMk ⟨g, hgt⟩) g by funext s; simp [b, f, hgt]]
    exact hcompE_deg (Gx.connectedComponentMk ⟨g, hgt⟩) g
      ⟨hgt, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  · by_cases hgt : x g = true
    · by_cases hgst : x (g * s.1) = true
      · have hadj : Gx.Adj ⟨g, hgt⟩ ⟨g * s.1, hgst⟩ :=
          (mulCayley_adj_iff_exists_mem hS_symm hS_one).mpr ⟨s, rfl⟩
        have hC := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
        simp only [b, f, hgt, hgst, ↓reduceDIte, hC]; exact hcompE_symm _ g s
      · simp only [b, f, hgt, hgst, ↓reduceDIte]; rw [hcompE_symm _ g s]
        exact hcompE_supp _ (g * s.1) (fun ⟨h, _⟩ ↦ hgst h) (invS hS_symm s)
    · by_cases hgst : x (g * s.1) = true
      · simp only [b, f, hgt, hgst, ↓reduceDIte]; symm
        have hsym := hcompE_symm (Gx.connectedComponentMk ⟨g * s.1, hgst⟩)
          (g * s.1) (invS hS_symm s)
        rw [show (g * s.1) * (invS hS_symm s).1 = g by simp [invS], invS_invS hS_symm s] at hsym
        exact hsym.trans (hcompE_supp _ g (fun ⟨h, _⟩ ↦ hgt h) s)
      · simp [b, f, hgt, hgst]
/-- For every group `H` and every finite subset `S : Finset H`, `evenShift H S` is sofic. -/
theorem evenShift_isSofic (S : Finset H) : (evenShift H S).IsSofic := by
  classical
  let S' : Finset H := (S ∪ S.image Inv.inv).erase 1
  have hS'_symm : ∀ s ∈ S', s⁻¹ ∈ S' := fun s hs ↦ by
    simp only [S', Finset.mem_erase, Finset.mem_union, Finset.mem_image] at hs ⊢
    exact ⟨by simpa using hs.1, hs.2.elim (fun h1 ↦ Or.inr ⟨s, h1, rfl⟩)
      fun ⟨t, ht, hEq⟩ ↦ Or.inl (by simpa [← hEq] using ht)⟩
  have hCayley : SimpleGraph.mulCayley (S' : Set H) = SimpleGraph.mulCayley (S : Set H) := by
    have hcoe : (S' : Set H) = ((S : Set H) ∪ (S : Set H)⁻¹) \ {1} := by
      ext g; simp only [S', Finset.coe_erase, Finset.coe_union, Finset.coe_image, Set.mem_sdiff,
        Set.mem_union, Set.mem_image, Set.mem_inv, Set.mem_singleton_iff, Finset.mem_coe]
      exact ⟨fun ⟨h2, h1⟩ ↦
          ⟨h2.elim Or.inl fun ⟨t, ht, hEq⟩ ↦ Or.inr (by simpa [← hEq] using ht), h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨h2.elim Or.inl fun h ↦ Or.inr ⟨g⁻¹, h, inv_inv g⟩, h1⟩⟩
    rw [hcoe, SimpleGraph.mulCayley_erase_one, SimpleGraph.mulCayley_union,
      SimpleGraph.mulCayley_inv, sup_idem]
  rw [← evenShift_eq_of_mulCayley_eq hCayley]
  exact ((evenCoverShift_isOfFiniteType S' hS'_symm).isSofic).of_isFactorMap
    (isFactorMap_evenCoverShift hS'_symm (Finset.notMem_erase 1 _))
end EvenShiftSofic
end Papers.arxiv_2304_07582
