module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.Mean
public import Papers.arxiv_2301_11255.Dilation
public import Papers.arxiv_2301_11255.PeriodicDecomp
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Joint Co-Tilings in Finitely Generated and Countable Abelian Groups

Formalizes Følner means on countable abelian groups (Remark 2.6) and all of Section 4 of Tom
Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$*
(`arXiv:2301.11255`, Discrete Analysis 2024:13): periodic decomposition for independent tiles in
countable abelian groups, coset reduction to finitely generated subgroups, finite orbits of joint
co-tiles in rank-$d$ finitely generated abelian groups, torsion obstructions on $\mathbb{Z} \times
G$, convolution invertibility of proper nonempty subsets in $\mathbb{Q}^{\mathbb{Z}/p\mathbb{Z}}$,
and the characterization of co-tiles in $\mathbb{Z} \times (\mathbb{Z}/p\mathbb{Z})$.

## Main declarations

- `IsFolnerSequence`, `HasFolnerMean`, `HasFolnerMean.unique`, `exists_isFolnerSequence`,
  `hasFolnerMean_div_card_of_finsetIndConv_eq_const`,
  `hasFolnerMean_inv_card_of_finsetIndConv_eq_one`, `card_eq_of_finsetIndConv_eq_one_countable`.
- `nonTorsionTupleFinset`, `finsetIndConvSeq`, `finsetIndConvTorsionPrefix`, `torsionDecompConst`,
  `structure_theorem_countable_abelian`, `structure_theorem_countable_abelian_single`.
- `torsionPart_eq_singleton_zero_of_isIndependentTileTuple`, `tileDiffSubgroup`,
  `periodic_decomposition_countable_abelian`, `coTile_subgroup_decomposition`,
  `rank_d_groups_independent_finite_coTiles`, `rank_d_groups_independent_coTile_finite_orbit`,
  `countable_abelian_rank_d_finite_restrictions`, `fiber_tile_coTile_iff`,
  `exists_nonperiodic_coTile_int_prod_finite`.
- `exists_conv_inv_zmod_prime`, `newman_int`, `coTile_prod_univ_iff`,
  `newman_int_prod_zmod_prime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255`):
- **Section 2**: Remark 2.6 (lines 451–453).
- **Section 4** (`\label{sec:countable_abelian}`, lines 755–924): Theorem 4.1 (lines 765–767),
  `\label{rem:fg_abelian_countable_abelian}` (lines 769–772),
  `\label{thm:rank_d_groups_indepednent_co_tile}` (lines 776–779), Remarks 4.4–4.5 (lines
  781–804), `\label{prop:newman_Z_mod_pZ}` (lines 807–813, 908–923),
  `\label{thm:structure_countable_abelian}` (lines 822–888), and
  `\label{lem:Z_mod_p_invertible}` (lines 890–904).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Følner sequences and Følner means on countable abelian groups -/

section FolnerMean

/-- A sequence `B : ℕ → Finset Γ` of nonempty finite subsets of an additive abelian group `Γ` is a
**Følner sequence** if `|B n \ (B n + g)| / |B n| → 0` as `n → ∞` for every `g : Γ`. -/
def IsFolnerSequence {Γ : Type*} [AddCommGroup Γ] (B : ℕ → Finset Γ) : Prop :=
  let _ : DecidableEq Γ := Classical.decEq Γ
  (∀ n : ℕ, (B n).Nonempty) ∧ ∀ g : Γ, Filter.Tendsto
    (fun n : ℕ ↦ (((B n \ (B n).image (· + g)).card : ℝ) / ((B n).card : ℝ)))
    Filter.atTop (nhds 0)
theorem isFolnerSequence_def {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] (B : ℕ → Finset Γ) :
    IsFolnerSequence B = ((∀ n : ℕ, (B n).Nonempty) ∧ ∀ g : Γ, Filter.Tendsto
      (fun n : ℕ ↦ (((B n \ (B n).image (· + g)).card : ℝ) / ((B n).card : ℝ)))
      Filter.atTop (nhds 0)) := by
  have h : ‹DecidableEq Γ› = Classical.decEq Γ :=
    funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst h; rfl
@[simp, grind =]
theorem isFolnerSequence_iff {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {B : ℕ → Finset Γ} :
    IsFolnerSequence B ↔ (∀ n : ℕ, (B n).Nonempty) ∧ ∀ g : Γ, Filter.Tendsto
      (fun n : ℕ ↦ (((B n \ (B n).image (· + g)).card : ℝ) / ((B n).card : ℝ)))
      Filter.atTop (nhds 0) := by rw [isFolnerSequence_def]
/-- A real-valued function `f : Γ → ℝ` **has Følner mean** `m` along `B : ℕ → Finset Γ` if its
averages `|B n|⁻¹ ∑_{w ∈ B n} f w` converge to `m` as `n → ∞`. -/
def HasFolnerMean {Γ : Type*} (B : ℕ → Finset Γ) (f : Γ → ℝ) (m : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ ((B n).card : ℝ)⁻¹ * ∑ w ∈ B n, f w) Filter.atTop (nhds m)
theorem hasFolnerMean_def {Γ : Type*} (B : ℕ → Finset Γ) (f : Γ → ℝ) (m : ℝ) :
    HasFolnerMean B f m = Filter.Tendsto
      (fun n : ℕ ↦ ((B n).card : ℝ)⁻¹ * ∑ w ∈ B n, f w) Filter.atTop (nhds m) := by rfl
@[simp, grind =]
theorem hasFolnerMean_iff {Γ : Type*} {B : ℕ → Finset Γ} {f : Γ → ℝ} {m : ℝ} :
    HasFolnerMean B f m ↔ Filter.Tendsto
      (fun n : ℕ ↦ ((B n).card : ℝ)⁻¹ * ∑ w ∈ B n, f w) Filter.atTop (nhds m) := by rfl
/-- Uniqueness of the Følner mean along a given sequence `B : ℕ → Finset Γ`. -/
theorem HasFolnerMean.unique {Γ : Type*} {B : ℕ → Finset Γ} {f : Γ → ℝ}
    {m₁ m₂ : ℝ} (h₁ : HasFolnerMean B f m₁) (h₂ : HasFolnerMean B f m₂) : m₁ = m₂ :=
  tendsto_nhds_unique (hasFolnerMean_iff.mp h₁) (hasFolnerMean_iff.mp h₂)
private theorem addGroup_fg_closure_of_finite {Γ : Type*} [AddCommGroup Γ] {S : Set Γ}
    (hS : S.Finite) : AddGroup.FG (AddSubgroup.closure S) := by
  let H := AddSubgroup.closure S
  refine AddGroup.fg_iff.mpr ⟨(Subtype.val : H → Γ) ⁻¹' S, ?_,
    hS.preimage Subtype.val_injective.injOn⟩
  have hmem : ∀ x (hx : x ∈ AddSubgroup.closure S),
      (⟨x, hx⟩ : H) ∈ AddSubgroup.closure ((Subtype.val : H → Γ) ⁻¹' S) := fun x hx ↦ by
    induction hx using AddSubgroup.closure_induction with
    | mem _ hy => exact AddSubgroup.subset_closure hy
    | zero => exact zero_mem _
    | add _ _ _ _ ihy ihz => exact add_mem ihy ihz
    | neg _ _ ihy => exact neg_mem ihy
  exact eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ hmem x hx
private theorem fg_equiv_pi_int_prod_finite (H : Type*) [AddCommGroup H] [AddGroup.FG H] :
    ∃ (r : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Fintype T),
      Nonempty ((Fin r → ℤ) × T ≃+ H) := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := H)
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨(pow_pos (hp i).pos (e i)).ne'⟩
  let β : ι → Type := fun i ↦ ZMod (p i ^ e i)
  let eFree : (Fin r → ℤ) ≃+ (Fin r →₀ ℤ) :=
    { toEquiv := Finsupp.equivFunOnFinite.symm
      map_add' := fun _ _ ↦ by ext i; simp [Finsupp.equivFunOnFinite] }
  let eTor : (∀ i : ι, β i) ≃+ DirectSum ι β :=
    { toFun := fun f ↦ ∑ i : ι, DirectSum.of β i (f i), invFun := fun d i ↦ d i
      left_inv := fun _ ↦ by ext i; simp [DirectSum.of_apply]
      right_inv := fun _ ↦ by ext i; simp [DirectSum.of_apply]
      map_add' := fun _ _ ↦ by ext i; simp [DirectSum.of_apply, Finset.sum_add_distrib] }
  exact ⟨r, ∀ i : ι, β i, inferInstance, inferInstance, ⟨(eFree.prodCongr eTor).trans φ.symm⟩⟩
private theorem folner_box_sdiff_ratio_le (r K n : ℕ) {v : Fin r → ℤ} (hv : v ∈ zdBox r K) :
    let M : ℕ := (n + 1) * (r + 1) * (K + 1)
    ∀ T : Type, ∀ [AddCommGroup T] [Fintype T] (t : T) {Γ : Type*} [AddCommGroup Γ]
      [DecidableEq Γ] (ψ : (Fin r → ℤ) × T →+ Γ), Function.Injective ψ →
      let B : Finset Γ := (zdBox r M ×ˢ (Finset.univ : Finset T)).image ψ
      (((B \ B.image (· + ψ (v, t))).card : ℝ) / (B.card : ℝ)) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  intro M T _ _ t Γ _ _ ψ hψ B
  have hK_le : K ≤ M := (Nat.le_succ K).trans
    (Nat.le_mul_of_pos_left (K + 1) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos r)))
  let B_in : Finset Γ := (zdBox r (M - K) ×ˢ (Finset.univ : Finset T)).image ψ
  have hsub₁ : B_in ⊆ B := Finset.image_subset_image <|
    Finset.product_subset_product_left (zdBox_mono (Nat.sub_le M K))
  have hsub₂ : B_in ⊆ B.image (· + ψ (v, t)) := fun x hx ↦ by
    obtain ⟨⟨u, s⟩, hus, rfl⟩ := Finset.mem_image.mp hx
    have hu : u ∈ zdBox r (M - K) := (Finset.mem_product.mp hus).1
    have huv : u - v ∈ zdBox r M := mem_zdBox_iff.mpr fun i ↦ by
      have := mem_zdBox_iff.mp hu i; have := mem_zdBox_iff.mp hv i; dsimp; omega
    refine Finset.mem_image.mpr ⟨ψ (u - v, s - t),
      Finset.mem_image.mpr ⟨(u - v, s - t), Finset.mem_product.mpr ⟨huv, Finset.mem_univ _⟩, rfl⟩,
      by rw [← map_add]; congr 1; ext <;> simp⟩
  have hcardB : B.card = (zdBox r M).card * Fintype.card T := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_product, Finset.card_univ]
  have hcardBin : B_in.card = (zdBox r (M - K)).card * Fintype.card T := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_product, Finset.card_univ]
  have hT_pos : (0 : ℝ) < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < ((zdBox r M).card : ℝ) := Nat.cast_pos.mpr (card_zdBox_pos r M)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    rw [hcardB]; exact_mod_cast Nat.mul_pos (card_zdBox_pos r M) Fintype.card_pos
  have hcard_le : ((B \ B.image (· + ψ (v, t))).card : ℝ) ≤
      (((zdBox r M).card : ℝ) - ((zdBox r (M - K)).card : ℝ)) * (Fintype.card T : ℝ) := by
    have hsdiff := Finset.sdiff_subset_sdiff (Finset.Subset.refl B) hsub₂
    have hrhs : (B \ B_in).card = B.card - B_in.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub₁]
    have h1 := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsdiff)
    rw [hrhs, Nat.cast_sub (Finset.card_le_card hsub₁), hcardB, hcardBin] at h1; push_cast at h1
    linarith
  have hdiv_le : (((B \ B.image (· + ψ (v, t))).card : ℝ) / (B.card : ℝ)) ≤
      1 - ((zdBox r (M - K)).card : ℝ) / ((zdBox r M).card : ℝ) := by
    rw [div_le_iff₀ hB_pos]; refine hcard_le.trans_eq ?_
    rw [hcardB]; push_cast; field_simp [hM_pos.ne', hT_pos.ne']
  refine hdiv_le.trans ?_; rw [card_zdBox, card_zdBox, Nat.cast_add, Nat.cast_one]; push_cast
  rw [Nat.cast_sub hK_le, ← div_pow]; let x : ℝ := (2 * (K : ℝ)) / (2 * (M : ℝ) + 1)
  have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hx_eq : ((2 * ((M : ℝ) - (K : ℝ)) + 1) / (2 * (M : ℝ) + 1)) = 1 + (-x) := by
    dsimp only [x]; field_simp [hden_pos.ne']; ring
  have hx_le_one : x ≤ 1 := (div_le_one hden_pos).mpr
    (by have : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hK_le; linarith)
  have h1 : 1 - (1 + (-x)) ^ r ≤ (r : ℝ) * x := by
    linarith [one_add_mul_le_pow (a := -x) (by linarith) r]
  rw [hx_eq]; refine h1.trans ?_; dsimp only [x]
  have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_div_assoc', div_le_iff₀ hden_pos, le_inv_mul_iff₀ hpos_n]
  have hnat : 2 * r * K * (n + 1) ≤ 2 * M := by
    dsimp only [M]; have := Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ K); nlinarith
  have hreal : (2 : ℝ) * r * K * (n + 1) ≤ 2 * M := by exact_mod_cast hnat
  linarith
/-- Every countable additive abelian group admits a Følner sequence. -/
theorem exists_isFolnerSequence (Γ : Type*) [AddCommGroup Γ] [Countable Γ] :
    ∃ B : ℕ → Finset Γ, IsFolnerSequence B := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Γ
  let H : ℕ → AddSubgroup Γ := fun n ↦ AddSubgroup.closure ((Finset.range n).image e : Set Γ)
  have hFG : ∀ n : ℕ, AddGroup.FG (H n) :=
    fun n ↦ addGroup_fg_closure_of_finite (Finset.finite_toSet _)
  choose r T instGrp instFin hEquiv using fun n : ℕ ↦ @fg_equiv_pi_int_prod_finite (H n) _ (hFG n)
  let φ : ∀ n : ℕ, (Fin (r n) → ℤ) × T n ≃+ H n := fun n ↦ (hEquiv n).some
  let S_sub : ∀ n : ℕ, Finset (H n) := fun n ↦ (Finset.range n).attach.image fun k ↦
    ⟨e k.1, AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem e k.2))⟩
  choose K hK using fun n ↦ exists_subset_zdBox ((S_sub n).image fun h ↦ ((φ n).symm h).1)
  let M : ℕ → ℕ := fun n ↦ (n + 1) * (r n + 1) * (K n + 1)
  let ψ : ∀ n : ℕ, (Fin (r n) → ℤ) × T n →+ Γ := fun n ↦ (H n).subtype.comp (φ n).toAddMonoidHom
  have hψ_inj : ∀ n : ℕ, Function.Injective (ψ n) :=
    fun n ↦ Subtype.val_injective.comp (φ n).injective
  let B : ℕ → Finset Γ := fun n ↦ @Finset.image ((Fin (r n) → ℤ) × T n) Γ _ (ψ n)
    (zdBox (r n) (M n) ×ˢ (@Finset.univ (T n) (instFin n)))
  refine ⟨B, isFolnerSequence_iff.mpr ⟨fun n ↦ ⟨ψ n (0, 0), Finset.mem_image.mpr
    ⟨(0, 0), Finset.mem_product.mpr ⟨mem_zdBox_iff.mpr fun _ ↦ by simp,
      @Finset.mem_univ (T n) (instFin n) 0⟩, rfl⟩⟩, fun g ↦ ?_⟩⟩
  obtain ⟨k₀, rfl⟩ := he g
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop k₀] with n hn
  let hk : H n := ⟨e k₀, AddSubgroup.subset_closure
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_range.mpr hn)))⟩
  have hv_box : ((φ n).symm hk).1 ∈ zdBox (r n) (K n) := hK n <| Finset.mem_image_of_mem _ <|
    Finset.mem_image.mpr ⟨⟨k₀, Finset.mem_range.mpr hn⟩, Finset.mem_attach _ _, rfl⟩
  let _ : AddCommGroup (T n) := instGrp n; let _ : Fintype (T n) := instFin n
  have hψ_eq : ψ n ((φ n).symm hk) = e k₀ := by simp [ψ, hk]
  simpa only [Prod.mk.eta, hψ_eq] using
    folner_box_sdiff_ratio_le (r n) (K n) n hv_box (T n) ((φ n).symm hk).2 (ψ n) (hψ_inj n)

/-- If a nonempty finite tile `F : Finset Γ` and a bounded function `f : Γ → ℝ` satisfy
`1_F * f = c`, then `f` has Følner mean `c / |F|` along every Følner sequence `B` in `Γ`. -/
theorem hasFolnerMean_div_card_of_finsetIndConv_eq_const {Γ : Type*} [AddCommGroup Γ]
    {B : ℕ → Finset Γ} (hB : IsFolnerSequence B) {F : Finset Γ} (hFne : F.Nonempty)
    {f : Γ → ℝ} (hbdd : Bornology.IsBounded (Set.range f)) {c : ℝ}
    (hconv : finsetIndConv F f = fun _ ↦ c) : HasFolnerMean B f (c / (F.card : ℝ)) := by
  let _ : DecidableEq Γ := Classical.decEq Γ
  rcases isFolnerSequence_iff.mp hB with ⟨hBne, hB_lim⟩
  rw [hasFolnerMean_iff, tendsto_iff_dist_tendsto_zero]
  obtain ⟨L, hL⟩ := hbdd.bddBelow; obtain ⟨U, hU⟩ := hbdd.bddAbove; let M : ℝ := max |L| |U|
  have hf_le : ∀ w : Γ, |f w| ≤ M := fun w ↦ by
    have := hL ⟨w, rfl⟩; have := hU ⟨w, rfl⟩
    exact abs_le.mpr ⟨by have := neg_le_neg (le_max_left |L| |U|); have := neg_abs_le L; linarith,
      by have := le_abs_self U; have := le_max_right |L| |U|; linarith⟩
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hFne)
  have hlim0 : Tendsto (fun n : ℕ ↦ (F.card : ℝ)⁻¹ *
      ∑ y ∈ F, (2 * M) * (((B n \ (B n).image (· + -y)).card : ℝ) / ((B n).card : ℝ)))
      atTop (nhds 0) := by
    have hsum0 : Tendsto (fun n : ℕ ↦
        ∑ y ∈ F, (2 * M) * (((B n \ (B n).image (· + -y)).card : ℝ) / ((B n).card : ℝ)))
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ F, (0 : ℝ) by simp]
      exact tendsto_finsetSum F fun y _ ↦ by
        simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * M)).mul (hB_lim (-y))
    simpa only [mul_zero] using (tendsto_const_nhds (x := (F.card : ℝ)⁻¹)).mul hsum0
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.of_forall fun n ↦ ?_) hlim0
  rw [Real.dist_eq]
  have hBn_pos : (0 : ℝ) < ((B n).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hBne n))
  have hprod_pos : (0 : ℝ) < (F.card : ℝ) * ((B n).card : ℝ) := mul_pos hF_pos hBn_pos
  have hshift_diff : ∀ y : Γ, |(∑ x ∈ B n, f (x - y)) - (∑ w ∈ B n, f w)| ≤
      (2 * M) * ((B n \ (B n).image (· + -y)).card : ℝ) := fun y ↦ by
    let T : Finset Γ := (B n).image (· + -y)
    have hinj : Function.Injective (fun x : Γ ↦ x + -y) := add_left_injective (-y)
    have hsumT : (∑ x ∈ B n, f (x - y)) = ∑ w ∈ T, f w := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_eq_add_neg]
    have hcardT : T.card = (B n).card := Finset.card_image_of_injective _ hinj
    have hsplit : ∀ U V : Finset Γ, ∑ w ∈ U, f w = (∑ w ∈ U \ V, f w) + (∑ w ∈ U ∩ V, f w) :=
      fun U V ↦ by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U V), Finset.sdiff_union_inter]
    have hS_split := hsplit (B n) T; have hT_split := hsplit T (B n)
    rw [Finset.inter_comm T (B n)] at hT_split
    have hcard_sdiff : (T \ B n).card = (B n \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter (B n) T
      have h2 := Finset.card_sdiff_add_card_inter T (B n)
      rw [Finset.inter_comm T (B n), hcardT] at h2; omega
    have hb1 : |∑ w ∈ T \ B n, f w| ≤ ((T \ B n).card : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun w (_ : w ∈ T \ B n) ↦ hf_le w
    have hb2 : |∑ w ∈ B n \ T, f w| ≤ ((B n \ T).card : ℝ) * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun w (_ : w ∈ B n \ T) ↦ hf_le w
    rw [hcard_sdiff] at hb1
    rw [hsumT, show (∑ w ∈ T, f w) - (∑ w ∈ B n, f w) =
      (∑ w ∈ T \ B n, f w) - (∑ w ∈ B n \ T, f w) by linarith]
    linarith [abs_sub (∑ w ∈ T \ B n, f w) (∑ w ∈ B n \ T, f w)]
  have hconv_sum : (∑ y ∈ F, ∑ x ∈ B n, f (x - y)) = ((B n).card : ℝ) * c := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ ↦ by
      simpa only [finsetIndConv_apply] using congrFun hconv x, Finset.sum_const, nsmul_eq_mul]
  have htotal : |(F.card : ℝ) * (∑ w ∈ B n, f w) - c * ((B n).card : ℝ)| ≤
      ∑ y ∈ F, (2 * M) * ((B n \ (B n).image (· + -y)).card : ℝ) := by
    rw [show (F.card : ℝ) * (∑ w ∈ B n, f w) - c * ((B n).card : ℝ) =
      -((∑ y ∈ F, ∑ x ∈ B n, f (x - y)) - ∑ y ∈ F, ∑ w ∈ B n, f w) by
        rw [hconv_sum, Finset.sum_const, nsmul_eq_mul]; ring, abs_neg, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ hshift_diff y)
  have hdiv : |((B n).card : ℝ)⁻¹ * (∑ w ∈ B n, f w) - c / (F.card : ℝ)| =
      |(F.card : ℝ) * (∑ w ∈ B n, f w) - c * ((B n).card : ℝ)| /
        ((F.card : ℝ) * ((B n).card : ℝ)) := by
    rw [← abs_of_pos hprod_pos, ← abs_div]; congr 1; field_simp [hF_pos.ne', hBn_pos.ne']
  rw [hdiv, div_le_iff₀ hprod_pos]; refine htotal.trans_eq ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hF_pos.ne', hBn_pos.ne']

/-- If a bounded function `f : Γ → ℝ` satisfies `1_F * f = 1`, then `f` has Følner mean `|F|⁻¹`
along every Følner sequence `B` in `Γ`. -/
theorem hasFolnerMean_inv_card_of_finsetIndConv_eq_one {Γ : Type*} [AddCommGroup Γ]
    {B : ℕ → Finset Γ} (hB : IsFolnerSequence B) {F : Finset Γ} {f : Γ → ℝ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : finsetIndConv F f = 1) :
    HasFolnerMean B f (F.card : ℝ)⁻¹ := by
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    simpa using congrFun hconv 0
  simpa only [one_div] using
    hasFolnerMean_div_card_of_finsetIndConv_eq_const hB hFne hbdd (c := 1) hconv

/-- In a countable additive abelian group `Γ`, any two finite subsets `F₁, F₂` satisfying
`1_{F_i} * f = 1` for a common bounded function `f : Γ → ℝ` have equal cardinality. -/
theorem card_eq_of_finsetIndConv_eq_one_countable {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    {F₁ F₂ : Finset Γ} {f : Γ → ℝ} (hbdd : Bornology.IsBounded (Set.range f))
    (h₁ : finsetIndConv F₁ f = 1) (h₂ : finsetIndConv F₂ f = 1) : F₁.card = F₂.card := by
  obtain ⟨B, hB⟩ := exists_isFolnerSequence Γ
  exact Nat.cast_injective <| inv_injective <|
    (hasFolnerMean_inv_card_of_finsetIndConv_eq_one hB hbdd h₁).unique
      (hasFolnerMean_inv_card_of_finsetIndConv_eq_one hB hbdd h₂)

end FolnerMean

/-! ### 2. Periodic decomposition structure theorem on countable abelian groups -/

section StructureCountableAbelian

/-- The finite set of non-torsion tuples `F_0^* × ⋯ × F_i^*` in an additive abelian group `Γ`,
where `F_t^* = nonTorsionPart (F t)`. -/
noncomputable def nonTorsionTupleFinset {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (i : Fin k) : Finset (Fin (i.1 + 1) → Γ) :=
  Fintype.piFinset fun t : Fin (i.1 + 1) ↦ nonTorsionPart (F ⟨t.1, by omega⟩)
theorem nonTorsionTupleFinset_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (i : Fin k) : nonTorsionTupleFinset F i =
      Fintype.piFinset fun t : Fin (i.1 + 1) ↦ nonTorsionPart (F ⟨t.1, by omega⟩) := by rfl
@[simp, grind =]
theorem mem_nonTorsionTupleFinset_iff {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    {F : Fin k → Finset Γ} {i : Fin k} {v : Fin (i.1 + 1) → Γ} :
    v ∈ nonTorsionTupleFinset F i ↔
      ∀ t : Fin (i.1 + 1), v t ∈ nonTorsionPart (F ⟨t.1, by omega⟩) := by
  exact Fintype.mem_piFinset
theorem card_nonTorsionTupleFinset {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (i : Fin k) : (nonTorsionTupleFinset F i).card =
      ∏ t : Fin (i.1 + 1), (nonTorsionPart (F ⟨t.1, by omega⟩)).card := by
  exact Fintype.card_piFinset _

/-- Iterated indicator convolution `1_{G (m - 1)} * ⋯ * 1_{G 0} * g` of the first `m` finite
subsets in `G : Fin k → Finset Γ` (for `m ≤ k`) applied to `g : Γ → R`. -/
def finsetIndConvSeq {Γ R : Type*} [AddCommGroup Γ] [Semiring R] {k : ℕ}
    (G : Fin k → Finset Γ) : ∀ m : ℕ, m ≤ k → (Γ → R) → (Γ → R)
  | 0, _, g => g
  | m + 1, hm, g => finsetIndConv (G ⟨m, hm⟩) (finsetIndConvSeq G m (Nat.le_of_succ_le hm) g)
@[simp]
theorem finsetIndConvSeq_zero {Γ R : Type*} [AddCommGroup Γ] [Semiring R] {k : ℕ}
    (G : Fin k → Finset Γ) (h0 : 0 ≤ k) (g : Γ → R) : finsetIndConvSeq G 0 h0 g = g := by rfl
@[simp]
theorem finsetIndConvSeq_succ {Γ R : Type*} [AddCommGroup Γ] [Semiring R] {k : ℕ}
    (G : Fin k → Finset Γ) (m : ℕ) (hm : m + 1 ≤ k) (g : Γ → R) :
    finsetIndConvSeq G (m + 1) hm g =
      finsetIndConv (G ⟨m, hm⟩) (finsetIndConvSeq G m (Nat.le_of_succ_le hm) g) := by rfl

/-- Iterated convolution `1_{(F i)^Tor} * ⋯ * 1_{(F 0)^Tor} * g` with the torsion parts of the
prefix `F 0, …, F i`. -/
noncomputable def finsetIndConvTorsionPrefix {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) (g : Γ → R) : Γ → R :=
  finsetIndConvSeq (fun j ↦ torsionPart (F j)) (i.1 + 1) i.2 g
theorem finsetIndConvTorsionPrefix_def {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) (g : Γ → R) : finsetIndConvTorsionPrefix F i g =
      finsetIndConvSeq (fun j ↦ torsionPart (F j)) (i.1 + 1) i.2 g := by rfl
@[simp]
theorem finsetIndConvTorsionPrefix_zero {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    {k : ℕ} (F : Fin k → Finset Γ) (hk : 0 < k) (g : Γ → R) :
    finsetIndConvTorsionPrefix F ⟨0, hk⟩ g = finsetIndConv (torsionPart (F ⟨0, hk⟩)) g := by rfl
theorem finsetIndConvTorsionPrefix_succ {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) (hi : i.1 + 1 < k) (g : Γ → R) :
    finsetIndConvTorsionPrefix F ⟨i.1 + 1, hi⟩ g =
      finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) (finsetIndConvTorsionPrefix F i g) := by rfl

/-- Explicit integer constant `C_i` in the countable abelian periodic decomposition recursion:
`C_0 = 1` and `C_{i+1} = |(F_{i+1})^Tor| * C_i + (-1)^{i+1} ∏_{s ≤ i} |F_s^*|`. -/
noncomputable def torsionDecompConst {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) : ∀ n : ℕ, n < k → ℤ
  | 0, _ => 1
  | n + 1, hn =>
    ((torsionPart (F ⟨n + 1, hn⟩)).card : ℤ) * torsionDecompConst F n (Nat.lt_of_succ_lt hn) +
      (-1 : ℤ) ^ (n + 1) * ∏ s : Fin (n + 1), ((nonTorsionPart (F ⟨s.1, by omega⟩)).card : ℤ)
@[simp]
theorem torsionDecompConst_zero {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (hk : 0 < k) : torsionDecompConst F 0 hk = 1 := by rfl
theorem torsionDecompConst_succ {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) (n : ℕ) (hn : n + 1 < k) :
    torsionDecompConst F (n + 1) hn =
      ((torsionPart (F ⟨n + 1, hn⟩)).card : ℤ) * torsionDecompConst F n (Nat.lt_of_succ_lt hn) +
        (-1 : ℤ) ^ (n + 1) *
          ∏ s : Fin (n + 1), ((nonTorsionPart (F ⟨s.1, by omega⟩)).card : ℤ) := by rfl

private def snocEquivCountable (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (funext fun s ↦ by simp [Fin.init]) (by simp)
  right_inv f := Fin.snoc_init_self f
private theorem sum_nonTorsionTupleFinset_zero {Γ M : Type*} [AddCommGroup Γ] [AddCommMonoid M]
    {k : ℕ} (hk : 0 < k) (F : Fin k → Finset Γ) (g : (Fin 1 → Γ) → M) :
    ∑ v ∈ nonTorsionTupleFinset F ⟨0, hk⟩, g v =
      ∑ u ∈ nonTorsionPart (F ⟨0, hk⟩), g (fun _ ↦ u) :=
  Finset.sum_bij (fun v _ ↦ v 0) (fun _ hv ↦ mem_nonTorsionTupleFinset_iff.mp hv 0)
    (fun _ _ _ _ h ↦ funext fun t ↦ by fin_cases t; exact h)
    (fun u hu ↦ ⟨fun _ ↦ u, mem_nonTorsionTupleFinset_iff.mpr fun t ↦ by fin_cases t; exact hu,
      rfl⟩)
    (fun _ _ ↦ congrArg g (funext fun t ↦ by fin_cases t; rfl))
private theorem sum_nonTorsionTupleFinset_succ {Γ M : Type*} [AddCommGroup Γ] [AddCommMonoid M]
    {k : ℕ} (F : Fin k → Finset Γ) (i : Fin k) (hi : i.1 + 1 < k)
    (g : (Fin (i.1 + 1 + 1) → Γ) → M) :
    ∑ v' ∈ nonTorsionTupleFinset F ⟨i.1 + 1, hi⟩, g v' =
      ∑ v ∈ nonTorsionTupleFinset F i,
        ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩), g (Fin.snoc v u) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v' _ ↦ (Fin.init v', v' (Fin.last (i.1 + 1))))
    (fun v' hv' ↦ Finset.mem_product.mpr ⟨mem_nonTorsionTupleFinset_iff.mpr fun t ↦ by
      simpa [Fin.init] using mem_nonTorsionTupleFinset_iff.mp hv' t.castSucc,
      by simpa using mem_nonTorsionTupleFinset_iff.mp hv' (Fin.last (i.1 + 1))⟩)
    (fun v₁ _ v₂ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, h1, h2])
    (fun ⟨v, u⟩ hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hv, hu⟩
      exact ⟨Fin.snoc v u, mem_nonTorsionTupleFinset_iff.mpr fun t ↦
        Fin.lastCases (by simpa using hu)
          (fun s ↦ by simpa using mem_nonTorsionTupleFinset_iff.mp hv s) t,
        Prod.ext (funext fun s ↦ by simp [Fin.init]) (by simp)⟩)
    (fun v' _ ↦ by simp only [Fin.snoc_init_self])
private noncomputable def approxPhiGamma {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (q : ℕ) (f : Γ → ℤ) (m : ℕ) (i : Fin k) (v : Fin (i.1 + 1) → Γ) (w : Γ) : ℝ :=
  ((m : ℝ)⁻¹ ^ (i.1 + 1)) * ∑ n : Fin (i.1 + 1) → Fin m,
    (f (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)
private theorem approxPhiGamma_mem_Icc {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (q : ℕ)
    {f : Γ → ℤ} (hbdd : Bornology.IsBounded (Set.range f)) {m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    (v : Fin (i.1 + 1) → Γ) (w : Γ) :
    approxPhiGamma q f m i v w ∈ Set.Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : 0 ≤ (m : ℝ)⁻¹ ^ (i.1 + 1) := by positivity
  have hcard : ((Finset.univ : Finset (Fin (i.1 + 1) → Fin m)).card : ℝ) =
      (m : ℝ) ^ (i.1 + 1) := by simp [Fintype.card_pi, Finset.prod_const]
  have hcan : (m : ℝ)⁻¹ ^ (i.1 + 1) * (m : ℝ) ^ (i.1 + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hm0, one_pow]
  let g : (Fin (i.1 + 1) → Fin m) → ℝ :=
    fun n ↦ (f (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)
  have hlo := Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ (intRangeMin f hbdd : ℝ))
    (g := g) fun _ _ ↦ Int.cast_le (R := ℝ).mpr (intRangeMin_le hbdd _)
  have hhi := Finset.sum_le_sum (s := Finset.univ) (f := g)
    (g := fun _ ↦ (intRangeMax f hbdd : ℝ)) fun _ _ ↦
      Int.cast_le (R := ℝ).mpr (le_intRangeMax hbdd _)
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlo hhi; rw [Set.mem_Icc, approxPhiGamma]
  exact ⟨by simpa only [← mul_assoc, hcan, one_mul, g] using mul_le_mul_of_nonneg_left hlo hpow,
    by simpa only [← mul_assoc, hcan, one_mul, g] using mul_le_mul_of_nonneg_left hhi hpow⟩

private theorem avg_dilation_torsion {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1)
    {q : ℕ} (hq : ∀ j : Fin k,
      primeProdLe (intRangeDiam f hbdd * (F j).card) * torsionOrderProd (F j) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (j : Fin k) (x : Γ) :
    ((finsetIndConv (torsionPart (F j)) f x : ℤ) : ℝ) = 1 - ∑ u ∈ nonTorsionPart (F j),
      (m : ℝ)⁻¹ * ∑ n : Fin m, (f (x - (1 + n.1.succ * q) • u) : ℝ) := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt : ∀ n : Fin m, ((finsetIndConv (torsionPart (F j)) f x : ℤ) : ℝ) = 1 -
      ∑ u ∈ nonTorsionPart (F j), (f (x - (1 + n.1.succ * q) • u) : ℝ) := fun n ↦ by
    let r := 1 + n.1.succ * q
    have hmod : r ≡ 1 [MOD (primeProdLe (intRangeDiam f hbdd * (F j).card) *
        torsionOrderProd (F j))] :=
      (show r ≡ 1 [MOD q] by rw [Nat.ModEq, Nat.add_mul_mod_self_right]).of_dvd (hq j)
    have hmod_tor : r ≡ 1 [MOD torsionOrderProd (F j)] := hmod.of_dvd (dvd_mul_left _ _)
    have hcop_tor : Nat.Coprime r (torsionOrderProd (F j)) := by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod_tor, ← Nat.gcd_rec, Nat.gcd_comm,
        Nat.gcd_one_left]
    have hdil := congrFun (dilation_lemma hbdd (ℓ := 1) (hconv j) (by omega) hmod) x
    rw [finsetIndConv_dilateTile_eq_sum (by omega) hcop_tor] at hdil
    have hunion : torsionPart (F j) ∪ nonTorsionPart (F j) = F j := by
      ext y; simp only [Finset.mem_union, mem_torsionPart_iff, mem_nonTorsionPart_iff]; tauto
    have hsplit : ∑ v ∈ F j, f (x - r • v) =
        finsetIndConv (torsionPart (F j)) f x + ∑ u ∈ nonTorsionPart (F j), f (x - r • u) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union (disjoint_torsionPart_nonTorsionPart (F j))]; congr 1
      rw [finsetIndConv_apply]; exact Finset.sum_congr rfl fun v hv ↦ by
        rw [nsmul_eq_self_of_mem_torsionPart (h0 j) hmod_tor hv]
    rw [hsplit] at hdil
    have hreal : ((finsetIndConv (torsionPart (F j)) f x : ℤ) : ℝ) +
        ∑ u ∈ nonTorsionPart (F j), (f (x - r • u) : ℝ) = 1 := by exact_mod_cast hdil
    linarith
  have havg : (m : ℝ)⁻¹ * ∑ _ : Fin m, ((finsetIndConv (torsionPart (F j)) f x : ℤ) : ℝ) =
      ((finsetIndConv (torsionPart (F j)) f x : ℤ) : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hm0]
  rw [← havg, Finset.sum_congr rfl fun n _ ↦ hpt n, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hm0, Finset.sum_comm, Finset.mul_sum]
private theorem approxPhiGamma_base {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (hk : 0 < k)
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1)
    {q : ℕ} (hq : ∀ j : Fin k,
      primeProdLe (intRangeDiam f hbdd * (F j).card) * torsionOrderProd (F j) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (w : Γ) :
    finsetIndConv (torsionPart (F ⟨0, hk⟩)) (fun x ↦ (f x : ℝ)) w = 1 -
      ∑ v ∈ nonTorsionTupleFinset F ⟨0, hk⟩, approxPhiGamma q f m ⟨0, hk⟩ v w := by
  have hcast : finsetIndConv (torsionPart (F ⟨0, hk⟩)) (fun x ↦ (f x : ℝ)) w =
      ((finsetIndConv (torsionPart (F ⟨0, hk⟩)) f w : ℤ) : ℝ) := by simp [finsetIndConv_apply]
  rw [hcast, avg_dilation_torsion h0 hbdd hconv hq hm ⟨0, hk⟩ w,
    sum_nonTorsionTupleFinset_zero hk]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [approxPhiGamma, pow_one]; congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)).symm _ _ fun _ ↦ by simp
private theorem approxPhiGamma_rec {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1)
    {q : ℕ} (hq : ∀ j : Fin k,
      primeProdLe (intRangeDiam f hbdd * (F j).card) * torsionOrderProd (F j) ∣ q)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → Γ) (w : Γ) :
    finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) (approxPhiGamma q f m i v) w = 1 -
      ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩),
        approxPhiGamma q f m ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finsetIndConv_apply]; simp only [approxPhiGamma, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ n : Fin (i.1 + 1) → Fin m,
      (∑ y ∈ torsionPart (F ⟨i.1 + 1, hi⟩),
        (f (w - y - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)) =
      1 - ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩), (m : ℝ)⁻¹ * ∑ n' : Fin m,
        (f (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t -
          (1 + n'.1.succ * q) • u) : ℝ) := fun n ↦ by
    have hswap : (∑ y ∈ torsionPart (F ⟨i.1 + 1, hi⟩),
        (f (w - y - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)) =
        ((finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) f
          (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℤ) : ℝ) := by
      rw [finsetIndConv_apply, Int.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [sub_right_comm]
    rw [hswap]; exact avg_dilation_torsion h0 hbdd hconv hq hm ⟨i.1 + 1, hi⟩ _
  rw [Finset.sum_congr rfl fun n _ ↦ hinner n, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, mul_sub,
    show (m : ℝ)⁻¹ ^ (i.1 + 1) * (m : ℝ) ^ (i.1 + 1) = 1 by
      rw [← mul_pow, inv_mul_cancel₀ hm0, one_pow], Finset.sum_comm, Finset.mul_sum]
  congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
  rw [← Finset.mul_sum, ← mul_assoc, ← pow_succ, ← Fintype.sum_prod_type']
  refine congrArg _ <| Fintype.sum_equiv (snocEquivCountable (i.1 + 1) (Fin m)) _ _ ?_
  rintro ⟨n, n'⟩; congr 2; rw [sub_sub]; congr 1; symm
  rw [Fin.sum_univ_castSucc]; simp [snocEquivCountable]
private theorem approxPhiGamma_telescope {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (q : ℕ)
    {f : Γ → ℤ} (hbdd : Bornology.IsBounded (Set.range f)) {m : ℕ} (hm : 1 ≤ m) (i : Fin k)
    (v : Fin (i.1 + 1) → Γ) (t₀ : Fin (i.1 + 1)) (w : Γ) :
    |approxPhiGamma q f m i v (w + (q : ℤ) • v t₀) - approxPhiGamma q f m i v w| ≤
      (m : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : 0 ≤ (m : ℝ)⁻¹ ^ (i.1 + 1) := by positivity
  rw [approxPhiGamma, approxPhiGamma, ← mul_sub, abs_mul, abs_of_nonneg hpow]
  let e := Equiv.piSplitAt t₀ (fun _ : Fin (i.1 + 1) ↦ Fin m)
  let term (x : Γ) (a : Fin m) (r : {t : Fin (i.1 + 1) // t ≠ t₀} → Fin m) : ℝ :=
    (f (x - ∑ t : Fin (i.1 + 1), (1 + (e.symm (a, r) t).1.succ * q) • v t) : ℝ)
  have hsplit : ∀ x : Γ, (∑ n : Fin (i.1 + 1) → Fin m,
      (f (x - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ)) =
      ∑ r, ∑ a, term x a r := fun x ↦
    (Fintype.sum_equiv e (fun n ↦ (f (x - ∑ t, (1 + (n t).1.succ * q) • v t) : ℝ))
      (fun p ↦ term x p.1 p.2) fun _ ↦ by simp [term]).trans (Fintype.sum_prod_type_right _)
  rw [hsplit, hsplit, ← Finset.sum_sub_distrib]
  have htele : ∀ r, |(∑ a, term (w + (q : ℤ) • v t₀) a r) - (∑ a, term w a r)| ≤
      (intRangeDiam f hbdd : ℝ) := fun r ↦ by
    let rest : Γ := ∑ t ∈ Finset.univ.erase t₀,
      (1 + (if h : t = t₀ then 0 else (r ⟨t, h⟩).1.succ) * q) • v t
    let g : ℕ → ℝ := fun a ↦ (f (w - rest - (1 + a * q) • v t₀) : ℝ)
    have hsum_eq : ∀ a : Fin m, ∑ t : Fin (i.1 + 1), (1 + (e.symm (a, r) t).1.succ * q) • v t =
        (1 + (a.1 + 1) * q) • v t₀ + rest := fun a ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      refine congrArg₂ (· + ·) (by simp [e]) (Finset.sum_congr rfl fun t ht ↦ ?_)
      have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht; simp [e, hne]
    have h1 : (∑ a, term (w + (q : ℤ) • v t₀) a r) = ∑ a ∈ Finset.range m, g a := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [term, hsum_eq a, g]; congr 2
      rw [show (1 + (a.1 + 1) * q) • v t₀ = (1 + a.1 * q) • v t₀ + (q : ℤ) • v t₀ by
        rw [Nat.succ_mul, ← add_assoc, add_nsmul, natCast_zsmul]]; abel
    have h2 : (∑ a, term w a r) = ∑ a ∈ Finset.range m, g (a + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [term, hsum_eq a, g]; congr 2; abel
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_range_sub' g m, abs_le]
    have hdiff : (intRangeMax f hbdd : ℝ) - (intRangeMin f hbdd : ℝ) =
        (intRangeDiam f hbdd : ℝ) := by exact_mod_cast intRangeMax_sub_intRangeMin f hbdd
    have hlo : ∀ n, (intRangeMin f hbdd : ℝ) ≤ g n :=
      fun _ ↦ Int.cast_le.mpr (intRangeMin_le hbdd _)
    have hhi : ∀ n, g n ≤ (intRangeMax f hbdd : ℝ) :=
      fun _ ↦ Int.cast_le.mpr (le_intRangeMax hbdd _)
    exact ⟨by linarith [hlo 0, hhi m], by linarith [hhi 0, hlo m]⟩
  have hcard : Fintype.card ({t : Fin (i.1 + 1) // t ≠ t₀} → Fin m) = m ^ i.1 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique, Nat.add_sub_cancel]
  have hsum_le : |∑ r, ((∑ a, term (w + (q : ℤ) • v t₀) a r) - (∑ a, term w a r))| ≤
      (m : ℝ) ^ i.1 * (intRangeDiam f hbdd : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] using
        Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ htele r
  refine (mul_le_mul_of_nonneg_left hsum_le hpow).trans_eq ?_
  rw [pow_succ, show (m : ℝ)⁻¹ ^ i.1 * (m : ℝ)⁻¹ * ((m : ℝ) ^ i.1 * (intRangeDiam f hbdd : ℝ)) =
    ((m : ℝ)⁻¹ * (m : ℝ)) ^ i.1 * ((m : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ)) by rw [mul_pow]; ring,
    inv_mul_cancel₀ hm0, one_pow, one_mul]
private theorem approxPhiGamma_conv {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (q : ℕ)
    {F : Fin k → Finset Γ} {f : Γ → ℤ} (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1)
    {m : ℕ} (hm : 1 ≤ m) (i : Fin k) (v : Fin (i.1 + 1) → Γ) (j : Fin k) (w : Γ) :
    finsetIndConv (F j) (approxPhiGamma q f m i v) w = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finsetIndConv_apply]; simp only [approxPhiGamma, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ n : Fin (i.1 + 1) → Fin m,
      ∑ y ∈ F j, (f (w - y - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) : ℝ) = 1 :=
    fun n ↦ by
      have hr : ∑ y ∈ F j,
          (f ((w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t) - y) : ℝ) = 1 := by
        exact_mod_cast congrFun (hconv j) (w - ∑ t : Fin (i.1 + 1), (1 + (n t).1.succ * q) • v t)
      rw [← hr]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sub_right_comm]
  rw [Finset.sum_congr rfl fun n _ ↦ hinner n, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ hm0, one_pow]
private theorem torsion_decomp_of_base_and_rec {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    {F : Fin k → Finset Γ} {f : Γ → ℤ} {φ : ∀ i : Fin k, (Fin (i.1 + 1) → Γ) → Γ → ℝ}
    (hbase : ∀ (hk : 0 < k) (w : Γ),
      finsetIndConv (torsionPart (F ⟨0, hk⟩)) (fun x ↦ (f x : ℝ)) w = 1 -
        ∑ v ∈ nonTorsionTupleFinset F ⟨0, hk⟩, φ ⟨0, hk⟩ v w)
    (hrec : ∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → Γ) (w : Γ),
      finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) (φ i v) w = 1 -
        ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) :
    ∀ (n : ℕ) (hn : n < k),
      finsetIndConvTorsionPrefix F ⟨n, hn⟩ (fun w ↦ (f w : ℝ)) =
        (-1 : ℝ) ^ (n + 1) • (∑ v ∈ nonTorsionTupleFinset F ⟨n, hn⟩, φ ⟨n, hn⟩ v) +
          fun _ ↦ (torsionDecompConst F n hn : ℝ) := by
  intro n; induction n with
  | zero =>
    intro hk; ext w
    simp only [finsetIndConvTorsionPrefix_zero, torsionDecompConst_zero, Int.cast_one,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, zero_add, pow_one, neg_one_mul]
    linarith [hbase hk w]
  | succ n ih =>
    intro hn; ext w
    rw [finsetIndConvTorsionPrefix_succ F ⟨n, Nat.lt_of_succ_lt hn⟩ hn,
      ih (Nat.lt_of_succ_lt hn), finsetIndConv_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
    have hconv_sum : (∑ v ∈ nonTorsionTupleFinset F ⟨n, Nat.lt_of_succ_lt hn⟩,
        ∑ y ∈ torsionPart (F ⟨n + 1, hn⟩), φ ⟨n, Nat.lt_of_succ_lt hn⟩ v (w - y)) =
        (∏ s : Fin (n + 1), ((nonTorsionPart (F ⟨s.1, by omega⟩)).card : ℝ)) -
          ∑ v' ∈ nonTorsionTupleFinset F ⟨n + 1, hn⟩, φ ⟨n + 1, hn⟩ v' w := by
      have h1 : ∀ v ∈ nonTorsionTupleFinset F ⟨n, Nat.lt_of_succ_lt hn⟩,
          (∑ y ∈ torsionPart (F ⟨n + 1, hn⟩), φ ⟨n, Nat.lt_of_succ_lt hn⟩ v (w - y)) =
          1 - ∑ u ∈ nonTorsionPart (F ⟨n + 1, hn⟩), φ ⟨n + 1, hn⟩ (Fin.snoc v u) w :=
        fun v _ ↦ hrec ⟨n, Nat.lt_of_succ_lt hn⟩ hn v w
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← sum_nonTorsionTupleFinset_succ F ⟨n, Nat.lt_of_succ_lt hn⟩ hn
          (fun v' ↦ φ ⟨n + 1, hn⟩ v' w), card_nonTorsionTupleFinset]; push_cast; rfl
    rw [hconv_sum, torsionDecompConst_succ]; push_cast
    rw [show (-1 : ℝ) ^ (n + 1 + 1) = -((-1 : ℝ) ^ (n + 1)) by rw [pow_succ]; ring]; ring

/-- **Periodic decomposition structure theorem on countable abelian groups**:
for finite subsets `F : Fin k → Finset Γ` containing `0` in a countable abelian group `Γ` and a
bounded integer-valued function `f : Γ → ℤ` satisfying `1_{F j} * f = 1` for all `j`, all tiles
share cardinality `S = max_j |F j|` and there exist functions `φ i v : Γ → [min f, max f]`
satisfying (a) the torsion-non-torsion recursion, (b) iterated torsion-prefix decomposition with
integer constant `torsionDecompConst F i.1 i.2` (equal to `1` at `i = 0`), (c) stabilizer
containment for `q = primeProdLe (intRangeDiam f hbdd * S) * ∏ j, torsionOrderProd (F j)`, and
(d) `1_{F j} * φ i v = 1` and Følner mean `S⁻¹`. -/
theorem structure_theorem_countable_abelian {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    {k : ℕ} {F : Fin k → Finset Γ} (h0 : ∀ j : Fin k, (0 : Γ) ∈ F j) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f))
    (hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1) :
  let S : ℕ := Finset.univ.sup fun j : Fin k ↦ (F j).card
  let q₁ : ℕ := primeProdLe (intRangeDiam f hbdd * S)
  let q₂ : ℕ := ∏ j : Fin k, torsionOrderProd (F j); let q : ℕ := q₁ * q₂
  (∀ j : Fin k, (F j).card = S) ∧
  ∃ φ : ∀ i : Fin k, (Fin (i.1 + 1) → Γ) → Γ → ℝ,
    (∀ i v w, (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ)) ∧
    (∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → Γ),
      finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) (φ i v) = fun w ↦ (1 : ℝ) -
        ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w) ∧
    (∀ i : Fin k, finsetIndConvTorsionPrefix F i (fun w ↦ (f w : ℝ)) =
      (-1 : ℝ) ^ (i.1 + 1) • (∑ v ∈ nonTorsionTupleFinset F i, φ i v) +
        fun _ ↦ (torsionDecompConst F i.1 i.2 : ℝ)) ∧
    (∀ (i : Fin k) (v : Fin (i.1 + 1) → Γ),
      AddSubgroup.closure (Set.range fun t : Fin (i.1 + 1) ↦ (q : ℤ) • v t) ≤
        funcStabilizer (φ i v)) ∧
    (∀ (i : Fin k) (v : Fin (i.1 + 1) → Γ),
      (∀ j : Fin k, finsetIndConv (F j) (φ i v) = 1) ∧
        ∀ B : ℕ → Finset Γ, IsFolnerSequence B → HasFolnerMean B (φ i v) (S : ℝ)⁻¹) := by
  intro S q₁ q₂ q
  have hq : ∀ j : Fin k,
      primeProdLe (intRangeDiam f hbdd * (F j).card) * torsionOrderProd (F j) ∣ q := fun j ↦
    mul_dvd_mul (primeProdLe_dvd_primeProdLe (Nat.mul_le_mul_left _
      (Finset.le_sup (f := fun s : Fin k ↦ (F s).card) (Finset.mem_univ j))))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hconv_real : ∀ j : Fin k, finsetIndConv (F j) (fun w ↦ (f w : ℝ)) = 1 := fun j ↦ by
    ext w; have h := congrFun (hconv j) w; rw [finsetIndConv_apply, Pi.one_apply] at h ⊢
    exact_mod_cast h
  have hS : ∀ j : Fin k, (F j).card = S := fun j ↦ le_antisymm
    (Finset.le_sup (f := fun s : Fin k ↦ (F s).card) (Finset.mem_univ j))
    (Finset.sup_le fun j' _ ↦ (card_eq_of_finsetIndConv_eq_one_countable
      (isBounded_range_cast_real hbdd) (hconv_real j') (hconv_real j)).le)
  let Idx := Σ i : Fin k, (Fin (i.1 + 1) → Γ) × Γ
  have hK : IsCompact (Set.pi Set.univ fun _ : Idx ↦
      Set.Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨x, hxK, ψ, hψ_mono, hψ_lim⟩ := hK.isSeqCompact
    (x := fun N p ↦ approxPhiGamma q f (N + 1) p.1 p.2.1 p.2.2)
    fun N p _ ↦ approxPhiGamma_mem_Icc q hbdd (Nat.le_add_left 1 N) p.1 p.2.1 p.2.2
  let φ : ∀ i : Fin k, (Fin (i.1 + 1) → Γ) → Γ → ℝ := fun i v w ↦ x ⟨i, v, w⟩
  have hlim : ∀ i v w,
      Tendsto (fun N ↦ approxPhiGamma q f (ψ N + 1) i v w) atTop (nhds (φ i v w)) :=
    fun i v w ↦ (tendsto_pi_nhds.mp hψ_lim) ⟨i, v, w⟩
  have hrange : ∀ i v w,
      (intRangeMin f hbdd : ℝ) ≤ φ i v w ∧ φ i v w ≤ (intRangeMax f hbdd : ℝ) :=
    fun i v w ↦ hxK ⟨i, v, w⟩ (Set.mem_univ _)
  have hbase : ∀ (hk : 0 < k) (w : Γ),
      finsetIndConv (torsionPart (F ⟨0, hk⟩)) (fun x ↦ (f x : ℝ)) w = 1 -
        ∑ v ∈ nonTorsionTupleFinset F ⟨0, hk⟩, φ ⟨0, hk⟩ v w := fun hk w ↦
    tendsto_nhds_unique (tendsto_const_nhds.congr fun N ↦
      approxPhiGamma_base hk h0 hbdd hconv hq (Nat.le_add_left 1 (ψ N)) w)
      (tendsto_const_nhds.sub (tendsto_finsetSum _ fun v _ ↦ hlim ⟨0, hk⟩ v w))
  have hrec : ∀ (i : Fin k) (hi : i.1 + 1 < k) (v : Fin (i.1 + 1) → Γ) (w : Γ),
      finsetIndConv (torsionPart (F ⟨i.1 + 1, hi⟩)) (φ i v) w = 1 -
        ∑ u ∈ nonTorsionPart (F ⟨i.1 + 1, hi⟩), φ ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w :=
    fun i hi v w ↦ tendsto_nhds_unique
      ((tendsto_finsetSum _ fun y _ ↦ hlim i v (w - y)).congr fun N ↦
        approxPhiGamma_rec h0 hbdd hconv hq (Nat.le_add_left 1 (ψ N)) i hi v w)
      (tendsto_const_nhds.sub (tendsto_finsetSum _ fun u _ ↦ hlim ⟨i.1 + 1, hi⟩ (Fin.snoc v u) w))
  refine ⟨hS, φ, hrange, fun i hi v ↦ funext fun w ↦ hrec i hi v w,
    fun i ↦ torsion_decomp_of_base_and_rec hbase hrec i.1 i.2, fun i v ↦ ?_, fun i v ↦ ?_⟩
  · refine (AddSubgroup.closure_le _).mpr fun _ ⟨t₀, ht₀⟩ w ↦ ?_; rw [← ht₀]
    have hψ_top : Tendsto (fun N : ℕ ↦ ((ψ N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop)
    have hbd0 : Tendsto (fun N : ℕ ↦ ((ψ N + 1 : ℕ) : ℝ)⁻¹ * (intRangeDiam f hbdd : ℝ))
        atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hψ_top).mul_const (intRangeDiam f hbdd : ℝ)
    exact sub_eq_zero.mp <| abs_nonpos_iff.mp <|
      le_of_tendsto_of_tendsto (((hlim i v (w + (q : ℤ) • v t₀)).sub (hlim i v w)).abs) hbd0
        (Eventually.of_forall fun N ↦
          approxPhiGamma_telescope q hbdd (Nat.le_add_left 1 (ψ N)) i v t₀ w)
  · have hconv_φ : ∀ j : Fin k, finsetIndConv (F j) (φ i v) = 1 := fun j ↦ funext fun w ↦
      tendsto_nhds_unique (tendsto_finsetSum _ fun y _ ↦ hlim i v (w - y))
        (tendsto_const_nhds.congr fun N ↦
          (approxPhiGamma_conv q hconv (Nat.le_add_left 1 (ψ N)) i v j w).symm)
    have hbdd_φ : Bornology.IsBounded (Set.range (φ i v)) :=
      (Metric.isBounded_Icc (intRangeMin f hbdd : ℝ) (intRangeMax f hbdd : ℝ)).subset
        fun _ ⟨w, hw⟩ ↦ hw ▸ hrange i v w
    refine ⟨hconv_φ, fun B hB ↦ ?_⟩; rcases k with _ | m; · exact i.elim0
    let j₀ : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    rw [← hS j₀]; exact hasFolnerMean_inv_card_of_finsetIndConv_eq_one hB hbdd_φ (hconv_φ j₀)
/-- Single-tile (`k = 1`) specialization of `structure_theorem_countable_abelian`, decomposing
`1_{F^Tor} * f = 1 - ∑_{u ∈ F^*} φ u` with `(q : ℤ) • u ∈ funcStabilizer (φ u)` for
`q = primeProdLe (intRangeDiam f hbdd * |F|) * torsionOrderProd F`. -/
theorem structure_theorem_countable_abelian_single {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    {F : Finset Γ} (h0 : (0 : Γ) ∈ F) {f : Γ → ℤ}
    (hbdd : Bornology.IsBounded (Set.range f)) (hconv : finsetIndConv F f = 1) :
    let q : ℕ := primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F
    ∃ φ : Γ → Γ → ℝ,
      (∀ u w, (intRangeMin f hbdd : ℝ) ≤ φ u w ∧ φ u w ≤ (intRangeMax f hbdd : ℝ)) ∧
      finsetIndConv (torsionPart F) (fun w ↦ (f w : ℝ)) =
        (fun w ↦ (1 : ℝ) - ∑ u ∈ nonTorsionPart F, φ u w) ∧
      (∀ u : Γ, (q : ℤ) • u ∈ funcStabilizer (φ u)) ∧
      (∀ u : Γ, finsetIndConv F (φ u) = 1 ∧
        ∀ B : ℕ → Finset Γ, IsFolnerSequence B → HasFolnerMean B (φ u) (F.card : ℝ)⁻¹) := by
  intro q; obtain ⟨_, φ₀, hrange, _, hdec, hstab, hmean⟩ :=
    structure_theorem_countable_abelian (F := fun _ : Fin 1 ↦ F) (fun _ ↦ h0) hbdd (fun _ ↦ hconv)
  have hS : (Finset.univ.sup fun _ : Fin 1 ↦ F.card) = F.card := by simp
  have hq_eq : primeProdLe (intRangeDiam f hbdd * (Finset.univ.sup fun _ : Fin 1 ↦ F.card)) *
      (∏ _ : Fin 1, torsionOrderProd F) = q := by simp [q]
  refine ⟨fun u ↦ φ₀ ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ u),
    fun u w ↦ hrange ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ u) w, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · ext w; have hw := congrFun (hdec ⟨0, Nat.zero_lt_one⟩) w
    simp only [finsetIndConvTorsionPrefix_zero, torsionDecompConst_zero, Int.cast_one,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, zero_add, pow_one,
      neg_one_mul] at hw
    rw [hw, sum_nonTorsionTupleFinset_zero Nat.zero_lt_one (fun _ : Fin 1 ↦ F)]; ring
  · refine hstab ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ u) ?_
    rw [show (Set.range fun _ : Fin 1 ↦
      ((primeProdLe (intRangeDiam f hbdd * (Finset.univ.sup fun _ : Fin 1 ↦ F.card)) *
        ∏ _ : Fin 1, torsionOrderProd F : ℕ) : ℤ) • u) = Set.range fun _ : Fin 1 ↦ (q : ℤ) • u by
      rw [hq_eq]]
    exact AddSubgroup.subset_closure ⟨0, rfl⟩
  · refine ⟨(hmean ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ u)).1 ⟨0, Nat.zero_lt_one⟩, fun B hB ↦ ?_⟩
    simpa only [hS] using (hmean ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ u)).2 B hB
end StructureCountableAbelian
/-! ### 3. Independent tiles, coset reduction, rank-`d` orbits, and fiber counterexamples -/
section IndependentAndRankD
/-- For an independent tuple of non-degenerate tiles (`(F j)^* ≠ ∅`), the only torsion element in
each tile `F j` is `0`. -/
theorem torsionPart_eq_singleton_zero_of_isIndependentTileTuple {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {F : Fin k → Finset Γ} (hF : IsIndependentTileTuple F)
    (hne : ∀ j : Fin k, (puncturedTile (F j)).Nonempty) (j : Fin k) :
    torsionPart (F j) = {0} := by
  ext x; rw [mem_torsionPart_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hxF, hx_tor⟩ ↦ ?_, fun hx ↦ ⟨hx ▸ hF.1 j, hx ▸ IsOfFinAddOrder.zero⟩⟩
  by_contra hx0; let w : Fin k → Γ := fun i ↦ if i = j then x else (hne i).choose
  have hw_mem : ∀ i : Fin k, w i ∈ puncturedTile (F i) := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simpa [w] using mem_puncturedTile_iff.mpr ⟨hxF, hx0⟩
    · simpa [w, hij] using (hne i).choose_spec
  obtain ⟨n, hn_pos, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx_tor
  let c : Fin k → ℤ := Pi.single j (n : ℤ)
  have hsum : ∑ i : Fin k, c i • w i = 0 := by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [c, Pi.single_eq_of_ne hij])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simpa [c, w, natCast_zsmul] using hnx
  have hn0 : (n : ℤ) = 0 := by
    simpa [c] using Fintype.linearIndependent_iff.mp (hF.2 w hw_mem) c hsum j
  omega
theorem nonTorsionPart_eq_puncturedTile_of_isIndependentTileTuple {Γ : Type*} [AddCommGroup Γ]
    {k : ℕ} {F : Fin k → Finset Γ} (hF : IsIndependentTileTuple F)
    (hne : ∀ j : Fin k, (puncturedTile (F j)).Nonempty) (j : Fin k) :
    nonTorsionPart (F j) = puncturedTile (F j) := by
  ext x; rw [mem_nonTorsionPart_iff, mem_puncturedTile_iff]
  refine ⟨fun ⟨hxF, hntor⟩ ↦ ⟨hxF, fun hx0 ↦ hntor (hx0 ▸ IsOfFinAddOrder.zero)⟩,
    fun ⟨hxF, hx0⟩ ↦ ⟨hxF, fun htor ↦ hx0 ?_⟩⟩
  have hmem : x ∈ torsionPart (F j) := mem_torsionPart_iff.mpr ⟨hxF, htor⟩
  rwa [torsionPart_eq_singleton_zero_of_isIndependentTileTuple hF hne j,
    Finset.mem_singleton] at hmem
private theorem finsetIndConvSeq_singleton_zero {Γ R : Type*} [AddCommGroup Γ] [Semiring R]
    {k : ℕ} {G : Fin k → Finset Γ} (hG : ∀ j : Fin k, G j = {0}) :
    ∀ (m : ℕ) (hm : m ≤ k) (g : Γ → R), finsetIndConvSeq G m hm g = g
  | 0, _, _ => rfl
  | m + 1, hm, g => by
    rw [finsetIndConvSeq_succ, finsetIndConvSeq_singleton_zero hG m (Nat.le_of_succ_le hm) g,
      hG ⟨m, hm⟩]; ext x; simp [finsetIndConv_apply]
private theorem eq_univ_of_isCoTile_singleton_zero {Γ : Type*} [AddCommGroup Γ] {A : Set Γ}
    (h : IsCoTile (({0} : Finset Γ) : Set Γ) A) : A = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]
  obtain ⟨y, ⟨hy0, hxA⟩, _⟩ := (isCoTile_coe_iff_existsUnique_mem.mp h) x
  rw [Finset.mem_singleton.mp hy0, sub_zero] at hxA; exact hxA
private theorem eq_singleton_zero_of_puncturedTile_eq_empty {Γ : Type*} [Zero Γ]
    {F : Finset Γ} (h0 : (0 : Γ) ∈ F) (hemp : puncturedTile F = ∅) : F = {0} := by
  ext x; simp only [Finset.mem_singleton]
  refine ⟨fun hxF ↦ by_contra fun hx0 ↦ ?_, fun hx ↦ hx ▸ h0⟩
  have hmem : x ∈ puncturedTile F := mem_puncturedTile_iff.mpr ⟨hxF, hx0⟩; simp [hemp] at hmem
/-- **Periodic decomposition for `k` independent tiles in a countable abelian group**:
the indicator function of any joint co-tile `A ⊆ Γ` for `k` independent tiles in a countable
additive abelian group `Γ` decomposes as a finite sum of `[0, 1]`-valued `k`-periodic functions
plus an integer constant. -/
theorem periodic_decomposition_countable_abelian {Γ : Type*} [AddCommGroup Γ] [Countable Γ]
    {k : ℕ} {F : Fin k → Finset Γ} (hF : IsIndependentTileTuple F) {A : Set Γ}
    (hA : IsJointCoTile (fun j : Fin k ↦ (F j : Set Γ)) A) :
    ∃ (r : ℕ) (ψ : Fin r → Γ → ℝ) (c : ℤ),
      (∀ j x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) ∧ (∀ j, IsKPeriodicFunc k (ψ j)) ∧
      ∀ x : Γ, Set.indicator A (1 : Γ → ℝ) x = (∑ j : Fin r, ψ j x) + (c : ℝ) := by
  classical
  cases k with
  | zero =>
    refine ⟨1, fun _ ↦ Set.indicator A (1 : Γ → ℝ), 0,
      fun _ x ↦ by by_cases hx : x ∈ A <;> simp [hx],
      fun _ ↦ isKPeriodicFunc_iff.mpr (by simp), fun x ↦ by simp⟩
  | succ m =>
    let k := m + 1
    by_cases hne : ∀ j : Fin k, (puncturedTile (F j)).Nonempty
    · have htor0 := torsionPart_eq_singleton_zero_of_isIndependentTileTuple hF hne
      have hntor := nonTorsionPart_eq_puncturedTile_of_isIndependentTileTuple hF hne
      let f : Γ → ℤ := Set.indicator A (1 : Γ → ℤ); have hbdd := isBounded_range_indicator_int A
      have hconv : ∀ j : Fin k, finsetIndConv (F j) f = 1 := fun j ↦
        (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)
      obtain ⟨_, φ, hrange, _, hdec, hstab, _⟩ :=
        structure_theorem_countable_abelian hF.1 hbdd hconv
      let S : ℕ := Finset.univ.sup fun j : Fin k ↦ (F j).card
      let q : ℕ := primeProdLe (intRangeDiam f hbdd * S) * ∏ j : Fin k, torsionOrderProd (F j)
      have hq_ne : q ≠ 0 := Nat.mul_ne_zero (primeProdLe_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ torsionOrderProd_ne_zero (F j))
      have hmin0 : (0 : ℝ) ≤ (intRangeMin f hbdd : ℝ) := by
        exact_mod_cast le_intRangeMin_of_forall_le (a := 0) hbdd fun x ↦ by
          by_cases hx : x ∈ A <;> simp [hx]
      have hmax1 : (intRangeMax f hbdd : ℝ) ≤ 1 := by
        exact_mod_cast intRangeMax_le_of_forall_le (b := 1) hbdd fun x ↦ by
          by_cases hx : x ∈ A <;> simp [hx]
      let i₀ : Fin k := ⟨m, Nat.lt_succ_self m⟩; let r : ℕ := (nonTorsionTupleFinset F i₀).card
      let e : Fin r ≃ {v // v ∈ nonTorsionTupleFinset F i₀} :=
        (nonTorsionTupleFinset F i₀).equivFin.symm
      have hφ_01 : ∀ (j : Fin r) (x : Γ), 0 ≤ φ i₀ (e j).1 x ∧ φ i₀ (e j).1 x ≤ 1 :=
        fun j x ↦ ⟨hmin0.trans (hrange i₀ (e j).1 x).1, (hrange i₀ (e j).1 x).2.trans hmax1⟩
      have hφ_per : ∀ j : Fin r, IsKPeriodicFunc k (φ i₀ (e j).1) := fun j ↦ by
        refine isKPeriodicFunc_iff_exists_subgroup.mpr ⟨AddSubgroup.closure
          (Set.range fun t : Fin k ↦ (q : ℤ) • (e j).1 t), ?_, hstab i₀ (e j).1⟩
        rw [rank_closure_smul_eq_of_linearIndependent hq_ne (hF.2 (e j).1 fun t ↦ by
          rw [← hntor t]; exact mem_nonTorsionTupleFinset_iff.mp (e j).2 t)]
      let C_int : ℤ := torsionDecompConst F i₀.1 i₀.2
      have hpref : finsetIndConvTorsionPrefix F i₀ (fun w ↦ (f w : ℝ)) = fun w ↦ (f w : ℝ) := by
        rw [finsetIndConvTorsionPrefix_def]
        exact finsetIndConvSeq_singleton_zero htor0 (i₀.1 + 1) i₀.2 _
      have hdecomp : ∀ x : Γ, Set.indicator A (1 : Γ → ℝ) x =
          (-1 : ℝ) ^ k * (∑ j : Fin r, φ i₀ (e j).1 x) + (C_int : ℝ) := fun x ↦ by
        have h := congrFun (hdec i₀) x; rw [hpref] at h
        simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at h
        have hind : (f x : ℝ) = Set.indicator A (1 : Γ → ℝ) x := by
          dsimp only [f]; by_cases hx : x ∈ A <;> simp [hx]
        have hsum : ∑ v ∈ nonTorsionTupleFinset F i₀, φ i₀ v x = ∑ j : Fin r, φ i₀ (e j).1 x := by
          rw [← Finset.sum_attach (nonTorsionTupleFinset F i₀) (fun v ↦ φ i₀ v x)]
          exact (Fintype.sum_equiv e (fun j ↦ φ i₀ (e j).1 x)
            (fun v ↦ φ i₀ v.1 x) fun _ ↦ rfl).symm
        rw [← hind, h, hsum]
      rcases Nat.even_or_odd k with heven | hodd
      · exact ⟨r, fun j ↦ φ i₀ (e j).1, C_int, hφ_01, hφ_per,
          fun x ↦ by rw [hdecomp x, heven.neg_one_pow, one_mul]⟩
      · refine ⟨r, fun j x ↦ 1 - φ i₀ (e j).1 x, C_int - (r : ℤ),
          fun j x ↦ ⟨by linarith [(hφ_01 j x).2], by linarith [(hφ_01 j x).1]⟩, fun j ↦ ?_,
          fun x ↦ ?_⟩
        · have hstab_eq : funcStabilizer (fun x ↦ 1 - φ i₀ (e j).1 x) =
              funcStabilizer (φ i₀ (e j).1) := by
            ext v; simp only [mem_funcStabilizer_iff]
            exact forall_congr' fun x ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          rw [isKPeriodicFunc_iff, hstab_eq]; exact hφ_per j
        · rw [hdecomp x, hodd.neg_one_pow, neg_one_mul, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring
    · push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
      have hFj₀ : F j₀ = {0} := eq_singleton_zero_of_puncturedTile_eq_empty (hF.1 j₀) hj₀
      have hA_univ : A = Set.univ :=
        eq_univ_of_isCoTile_singleton_zero (by simpa [hFj₀] using hA j₀)
      exact ⟨0, Fin.elim0, 1, fun j ↦ j.elim0, fun j ↦ j.elim0, fun x ↦ by simp [hA_univ]⟩
/-- The subgroup `Γ₀ ≤ Γ` generated by the union of difference sets `⋃ j, (F j - F j)`. -/
def tileDiffSubgroup {Γ ι : Type*} [AddCommGroup Γ] (F : ι → Finset Γ) : AddSubgroup Γ :=
  AddSubgroup.closure (⋃ j : ι, ((F j : Set Γ) - (F j : Set Γ)))
theorem tileDiffSubgroup_def {Γ ι : Type*} [AddCommGroup Γ] (F : ι → Finset Γ) :
    tileDiffSubgroup F = AddSubgroup.closure (⋃ j : ι, ((F j : Set Γ) - (F j : Set Γ))) := by rfl
theorem subset_tileDiffSubgroup {Γ ι : Type*} [AddCommGroup Γ] {F : ι → Finset Γ} {j : ι}
    (h0 : (0 : Γ) ∈ F j) : (F j : Set Γ) ⊆ (tileDiffSubgroup F : Set Γ) := fun y hy ↦ by
  rw [tileDiffSubgroup_def]
  exact AddSubgroup.subset_closure <| Set.mem_iUnion.mpr ⟨j, ⟨y, hy, 0, h0, sub_zero y⟩⟩
theorem fg_tileDiffSubgroup {Γ ι : Type*} [AddCommGroup Γ] [Finite ι] (F : ι → Finset Γ) :
    AddGroup.FG (tileDiffSubgroup F) := by
  classical
  rw [tileDiffSubgroup_def]; refine addGroup_fg_closure_of_finite (Set.finite_iUnion fun j ↦ ?_)
  have heq : ((F j : Set Γ) - (F j : Set Γ)) =
      (((F j ×ˢ F j).image fun p ↦ p.1 - p.2 : Finset Γ) : Set Γ) := by ext x; simp [Set.mem_sub]
  rw [heq]; exact Finset.finite_toSet _
private theorem isCoTile_subgroup_cosets_iff {Γ : Type*} [AddCommGroup Γ] {H : AddSubgroup Γ}
    {S : Set Γ} (hS : S ⊆ (H : Set Γ)) (A : Set Γ) :
    IsCoTile S A ↔ ∀ x : Γ, IsCoTile ((Subtype.val : H → Γ) ⁻¹' S) {g : H | x + g.1 ∈ A} := by
  simp only [isCoTile_iff_existsUnique]; refine ⟨fun h x h₀ ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨⟨s, hsS⟩, ⟨a, haA⟩⟩, hsa, huniq⟩ := h (x + h₀.1)
    let sH : H := ⟨s, hS hsS⟩; have h1 : s + a = x + h₀.1 := hsa
    have hmemA : x + (h₀ - sH).1 ∈ A := by
      simpa [sH, show x + (h₀.1 - s) = a by rw [← add_sub_assoc, ← h1]; abel] using haA
    refine ⟨⟨⟨sH, hsS⟩, ⟨h₀ - sH, hmemA⟩⟩, by ext; dsimp [sH]; abel, ?_⟩
    rintro ⟨⟨s₁, hs₁S⟩, ⟨g₁, hg₁A⟩⟩ hsum
    have hval : s₁.1 + g₁.1 = h₀.1 := congrArg Subtype.val hsum
    have hpair := huniq ⟨⟨s₁.1, hs₁S⟩, ⟨x + g₁.1, hg₁A⟩⟩ (by dsimp; rw [← hval]; abel)
    have hs₁_eq : s₁ = sH := Subtype.ext (congrArg (fun p ↦ p.1.1) hpair)
    have hg₁_eq : g₁ = h₀ - sH := Subtype.ext (by
      dsimp [sH]; rw [← hval, show s₁.1 = s from congrArg Subtype.val hs₁_eq]; abel)
    ext <;> simp [hs₁_eq, hg₁_eq]
  · obtain ⟨⟨⟨sH, hsS⟩, ⟨g₀, hg₀A⟩⟩, hsum, huniq⟩ := h x 0
    have hval : sH.1 + g₀.1 = 0 := congrArg Subtype.val hsum
    refine ⟨⟨⟨sH.1, hsS⟩, ⟨x + g₀.1, hg₀A⟩⟩, by
      dsimp; rw [show sH.1 + (x + g₀.1) = x + (sH.1 + g₀.1) by abel, hval, add_zero], ?_⟩
    rintro ⟨⟨s₁, hs₁S⟩, ⟨a₁, ha₁A⟩⟩ hsa₁
    let s₁H : H := ⟨s₁, hS hs₁S⟩; have h1 : s₁ + a₁ = x := hsa₁
    have hg₁A : x + (-s₁H).1 ∈ A := by
      simpa [s₁H, show x + -s₁ = a₁ by rw [← h1]; abel] using ha₁A
    have hpair := huniq ⟨⟨s₁H, hs₁S⟩, ⟨-s₁H, hg₁A⟩⟩ (by ext; simp)
    have hs_eq : s₁ = sH.1 := congrArg (fun p ↦ p.1.1.1) hpair
    have hg_eq : -s₁ = g₀.1 := congrArg (fun p ↦ p.2.1.1) hpair
    have ha_eq : a₁ = x + g₀.1 := by rw [← h1, ← hg_eq]; abel
    ext <;> simp [hs_eq, ha_eq]
/-- **Coset decomposition of joint co-tilings over the difference subgroup**:
for tiles `F : ι → Finset Γ` containing `0`, each `F j` is contained in `Γ₀ = tileDiffSubgroup F`
and `A ⊆ Γ` is a joint co-tile for `F` in `Γ` if and only if every coset slice
`{g : Γ₀ | x + g.1 ∈ A}` (`x : Γ`, giving `A ∩ Γ₀` at `x = 0`) is a joint co-tile in `Γ₀`. -/
theorem coTile_subgroup_decomposition {Γ ι : Type*} [AddCommGroup Γ] {F : ι → Finset Γ}
    (h0 : ∀ j : ι, (0 : Γ) ∈ F j) (A : Set Γ) :
    let Γ₀ := tileDiffSubgroup F
    (∀ j : ι, (F j : Set Γ) ⊆ (Γ₀ : Set Γ)) ∧
    (IsJointCoTile (fun j : ι ↦ (F j : Set Γ)) A ↔
      ∀ x : Γ, IsJointCoTile (fun j : ι ↦ (Subtype.val : Γ₀ → Γ) ⁻¹' (F j : Set Γ))
        {g : Γ₀ | x + g.1 ∈ A}) :=
  ⟨fun j ↦ subset_tileDiffSubgroup (h0 j), by
    simp only [isJointCoTile_iff]; rw [forall_comm]
    exact forall_congr' fun j ↦ isCoTile_subgroup_cosets_iff (subset_tileDiffSubgroup (h0 j)) A⟩
private theorem isCoTile_preimage_add_right {Γ : Type*} [AddCommGroup Γ] {S A : Set Γ}
    (h : IsCoTile S A) (v : Γ) : IsCoTile S ((fun x ↦ x + v) ⁻¹' A) := by
  rw [isCoTile_iff_existsUnique] at h ⊢; intro g
  obtain ⟨⟨⟨s, hsS⟩, ⟨a, haA⟩⟩, hsa, huniq⟩ := h (g + v); have h1 : s + a = g + v := hsa
  refine ⟨⟨⟨s, hsS⟩, ⟨a - v, by simpa [sub_add_cancel] using haA⟩⟩,
    by dsimp; rw [show s + (a - v) = (s + a) - v by abel, h1, add_sub_cancel_right], ?_⟩
  rintro ⟨⟨s₁, hs₁S⟩, ⟨a₁, ha₁⟩⟩ hsum; have hs1 : s₁ + a₁ = g := hsum
  have hpair := huniq ⟨⟨s₁, hs₁S⟩, ⟨a₁ + v, ha₁⟩⟩ (by dsimp; rw [← hs1]; abel)
  have hs_eq : s₁ = s := congrArg (fun p ↦ p.1.1) hpair
  have ha_eq : a₁ = a - v := eq_sub_of_add_eq (congrArg (fun p ↦ p.2.1) hpair)
  ext <;> simp [hs_eq, ha_eq]
private theorem isCoTile_image_add {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {F : Finset Γ} {A : Set Γ} (h : IsCoTile (F : Set Γ) A) (t : Γ) :
    IsCoTile ((F.image (· + t) : Finset Γ) : Set Γ) A := by
  rw [isCoTile_coe_iff_existsUnique_mem] at h ⊢; intro x
  obtain ⟨y, ⟨hyF, hxA⟩, huniq⟩ := h (x - t)
  refine ⟨y + t, ⟨Finset.mem_image_of_mem _ hyF,
    by rwa [show x - (y + t) = (x - t) - y by abel]⟩, fun y' ⟨hy'F, hx'A⟩ ↦ ?_⟩
  obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hy'F
  rw [huniq u ⟨huF, by rwa [show (x - t) - u = x - (u + t) by abel]⟩]
private theorem closure_smul_le_of_dvd_countable {Γ ι : Type*} [AddCommGroup Γ] {q₁ q₂ : ℕ}
    (hdvd : q₁ ∣ q₂) (v : ι → Γ) :
    AddSubgroup.closure (Set.range fun t ↦ (q₂ : ℤ) • v t) ≤
      AddSubgroup.closure (Set.range fun t ↦ (q₁ : ℤ) • v t) := by
  obtain ⟨c, rfl⟩ := hdvd; refine (AddSubgroup.closure_le _).mpr fun _ ⟨t, ht⟩ ↦ ?_
  rw [← ht]; dsimp only
  rw [show ((q₁ * c : ℕ) : ℤ) • v t = (c : ℤ) • ((q₁ : ℤ) • v t) by
    rw [Nat.cast_mul, mul_comm, mul_smul]]
  exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self t)) (c : ℤ)
private theorem exists_finiteIndex_period_of_fg {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]
    {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal)) {F : Fin d → Finset Γ}
    (hF : IsIndependentTileTuple F) :
    ∃ L : AddSubgroup Γ, L.FiniteIndex ∧
      ∀ A : Set Γ, IsJointCoTile (fun j : Fin d ↦ (F j : Set Γ)) A → A + (L : Set Γ) = A := by
  classical
  obtain ⟨r, T, instG, instF, ⟨e⟩⟩ := fg_equiv_pi_int_prod_finite Γ
  let _ : AddCommGroup T := instG; let _ : Fintype T := instF
  have _ : Countable Γ := Countable.of_equiv _ e.toEquiv
  cases d with
  | zero =>
    have hbot_rank : Module.rank ℤ (⊥ : AddSubgroup Γ) = ((0 : ℕ) : Cardinal) := by simp
    exact ⟨⊥, (finiteIndex_iff_rank_eq_of_fg hΓ ⊥).mpr hbot_rank, fun A _ ↦
      add_coe_eq_self_iff.mpr fun c l hl ↦ by rw [AddSubgroup.mem_bot.mp hl, add_zero]⟩
  | succ m =>
    let d := m + 1
    by_cases hne : ∀ j : Fin d, (puncturedTile (F j)).Nonempty
    · have htor0 := torsionPart_eq_singleton_zero_of_isIndependentTileTuple hF hne
      have hntor := nonTorsionPart_eq_puncturedTile_of_isIndependentTileTuple hF hne
      let i₀ : Fin d := ⟨m, Nat.lt_succ_self m⟩
      let S : ℕ := Finset.univ.sup fun j : Fin d ↦ (F j).card
      let qB : ℕ := primeProdLe (1 * S) * ∏ j : Fin d, torsionOrderProd (F j)
      have hqB_ne : qB ≠ 0 := Nat.mul_ne_zero (primeProdLe_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ torsionOrderProd_ne_zero (F j))
      let L : AddSubgroup Γ := ⨅ v ∈ nonTorsionTupleFinset F i₀,
        AddSubgroup.closure (Set.range fun t : Fin d ↦ (qB : ℤ) • v t)
      have hL_fi : L.FiniteIndex := AddSubgroup.finiteIndex_iInf'
        (s := nonTorsionTupleFinset F i₀)
        (fun v ↦ AddSubgroup.closure (Set.range fun t : Fin d ↦ (qB : ℤ) • v t)) fun v hv ↦ by
          rw [finiteIndex_iff_rank_eq_of_fg hΓ]
          refine rank_closure_smul_eq_of_linearIndependent hqB_ne (hF.2 v fun t ↦ ?_)
          rw [← hntor t]; exact mem_nonTorsionTupleFinset_iff.mp hv t
      refine ⟨L, hL_fi, fun A hA ↦ add_coe_eq_self_iff_le_funcStabilizer_indicator.mpr ?_⟩
      let f : Γ → ℤ := Set.indicator A (1 : Γ → ℤ); have hbdd := isBounded_range_indicator_int A
      have hconv : ∀ j : Fin d, finsetIndConv (F j) f = 1 := fun j ↦
        (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)
      obtain ⟨_, φ, _, _, hdec, hstab, _⟩ := structure_theorem_countable_abelian hF.1 hbdd hconv
      have hpref : finsetIndConvTorsionPrefix F i₀ (fun w ↦ (f w : ℝ)) = fun w ↦ (f w : ℝ) := by
        rw [finsetIndConvTorsionPrefix_def]
        exact finsetIndConvSeq_singleton_zero htor0 (i₀.1 + 1) i₀.2 _
      have hdvd : (primeProdLe (intRangeDiam f hbdd * S) *
          ∏ j : Fin d, torsionOrderProd (F j)) ∣ qB :=
        mul_dvd_mul_right
          (primeProdLe_dvd_primeProdLe (Nat.mul_le_mul_right S (intRangeDiam_indicator_le A))) _
      intro u hu x; refine Int.cast_injective (α := ℝ) ?_
      have hx₁ := congrFun (hdec i₀) (x + u); have hx₂ := congrFun (hdec i₀) x
      rw [hpref] at hx₁ hx₂
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hx₁ hx₂
      rw [hx₁, hx₂]; congr 2; refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact (hstab i₀ v (closure_smul_le_of_dvd_countable hdvd v
        (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp hu v) hv))) x
    · push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
      have hFj₀ : F j₀ = {0} := eq_singleton_zero_of_puncturedTile_eq_empty (hF.1 j₀) hj₀
      refine ⟨⊤, inferInstance, fun A hA ↦ ?_⟩
      have hA_univ : A = Set.univ :=
        eq_univ_of_isCoTile_singleton_zero (by simpa [hFj₀] using hA j₀)
      rw [hA_univ]; exact add_coe_eq_self_iff.mpr fun _ _ _ ↦ by simp
/-- In a finitely generated abelian group `Γ` of `ℤ`-rank `d`, an independent `d`-tuple of tiles
admits only finitely many joint co-tiles. -/
theorem rank_d_groups_independent_finite_coTiles {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]
    {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal)) {F : Fin d → Finset Γ}
    (hF : IsIndependentTileTuple F) :
    {A : Set Γ | IsJointCoTile (fun j : Fin d ↦ (F j : Set Γ)) A}.Finite := by
  obtain ⟨L, hL_fi, hL_per⟩ := exists_finiteIndex_period_of_fg hΓ hF
  have _ : Finite (Γ ⧸ L) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hL_fi
  let π : Γ →+ Γ ⧸ L := QuotientAddGroup.mk' L
  refine (Set.finite_range fun S : Set (Γ ⧸ L) ↦ π ⁻¹' S).subset fun A hA ↦ ⟨π '' A, ?_⟩
  have hper := hL_per A hA; ext x; simp only [Set.mem_preimage, Set.mem_image]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hsub : x - a ∈ L := (QuotientAddGroup.eq_zero_iff (x - a)).mp
    (show π (x - a) = 0 by rw [map_sub, hax, sub_self])
  simpa using (add_coe_eq_self_iff.mp hper a (x - a) hsub).mpr ha
/-- **Finite orbit and periodicity of joint co-tiles in rank-`d` finitely generated abelian
groups**: for an independent `d`-tuple of tiles in a finitely generated abelian group `Γ` of
`ℤ`-rank `d`, every joint co-tile `A ⊆ Γ` has finite translation orbit and is `d`-periodic, and
the set of all joint co-tiles is finite. -/
theorem rank_d_groups_independent_coTile_finite_orbit {Γ : Type*} [AddCommGroup Γ]
    [AddGroup.FG Γ] {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal)) {F : Fin d → Finset Γ}
    (hF : IsIndependentTileTuple F) {A : Set Γ}
    (hA : IsJointCoTile (fun j : Fin d ↦ (F j : Set Γ)) A) :
    (Set.range fun v : Γ ↦ (fun x ↦ x + v) ⁻¹' A).Finite ∧ IsKPeriodicSet d A ∧
      {B : Set Γ | IsJointCoTile (fun j : Fin d ↦ (F j : Set Γ)) B}.Finite := by
  have hfin := rank_d_groups_independent_finite_coTiles hΓ hF
  obtain ⟨L, hL_fi, hL_per⟩ := exists_finiteIndex_period_of_fg hΓ hF
  refine ⟨hfin.subset ?_,
    isKPeriodicSet_iff.mpr ⟨L, (finiteIndex_iff_le_rank_of_fg hΓ L).mp hL_fi, hL_per A hA⟩, hfin⟩
  rintro _ ⟨v, rfl⟩; exact isJointCoTile_iff.mpr fun j ↦ isCoTile_preimage_add_right (hA j) v
/-- For an independent `d`-tuple of tiles `F` in an abelian group `Γ` whose difference subgroup
`Γ₀ = tileDiffSubgroup F` has `ℤ`-rank `d`, the restrictions `A ∩ Γ₀` of all joint co-tiles `A` of
`F` range over a finite collection of subsets of `Γ`. -/
theorem countable_abelian_rank_d_finite_restrictions {Γ : Type*} [AddCommGroup Γ] {d : ℕ}
    {F : Fin d → Finset Γ} (hF : IsIndependentTileTuple F)
    (hΓ₀ : Module.rank ℤ (tileDiffSubgroup F) = (d : Cardinal)) :
    {S : Set Γ | ∃ A : Set Γ, IsJointCoTile (fun j : Fin d ↦ (F j : Set Γ)) A ∧
      S = A ∩ (tileDiffSubgroup F : Set Γ)}.Finite := by
  classical
  let Γ₀ := tileDiffSubgroup F; have _ : AddGroup.FG Γ₀ := fg_tileDiffSubgroup F
  let F₀ : Fin d → Finset Γ₀ := fun j ↦ (F j).subtype (· ∈ Γ₀)
  have hF₀_coe : ∀ j : Fin d, (F₀ j : Set Γ₀) = (Subtype.val : Γ₀ → Γ) ⁻¹' (F j : Set Γ) :=
    fun j ↦ by ext g; simp [F₀]
  have hF₀ : IsIndependentTileTuple F₀ := by
    refine isIndependentTileTuple_iff.mpr ⟨fun j ↦ Finset.mem_subtype.mpr (hF.1 j), fun v hv ↦ ?_⟩
    have hv_Γ : LinearIndependent ℤ (fun j : Fin d ↦ (v j).1) := hF.2 _ fun j ↦ by
      rcases mem_puncturedTile_iff.mp (hv j) with ⟨hvj, hne0⟩
      exact mem_puncturedTile_iff.mpr ⟨Finset.mem_subtype.mp hvj, fun h0 ↦ hne0 (Subtype.ext h0)⟩
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hval := congrArg Γ₀.subtype hg
    simp only [map_sum, map_zsmul, map_zero, AddSubgroup.coe_subtype] at hval
    exact Fintype.linearIndependent_iff.mp hv_Γ g hval j
  refine ((rank_d_groups_independent_finite_coTiles hΓ₀ hF₀).image
    fun A₀ : Set Γ₀ ↦ (Subtype.val : Γ₀ → Γ) '' A₀).subset ?_
  rintro _ ⟨A, hA, rfl⟩
  have hslice : IsJointCoTile (fun j : Fin d ↦ (F₀ j : Set Γ₀)) {g : Γ₀ | g.1 ∈ A} := by
    simpa only [hF₀_coe, zero_add] using ((coTile_subgroup_decomposition hF.1 A).2.mp hA) 0
  refine ⟨{g : Γ₀ | g.1 ∈ A}, hslice, ?_⟩
  ext x; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨g, hgA, hgx⟩ ↦ ⟨hgx ▸ hgA, hgx ▸ g.2⟩, fun ⟨hxA, hxΓ₀⟩ ↦ ⟨⟨x, hxΓ₀⟩, hxA, rfl⟩⟩
/-- For any finite additive abelian group `G`, the co-tiles of the fiber tile `{1} × G` in
`ℤ × G` are precisely the graphs `{(n, g n) | n : ℤ}` of sequences `g : ℤ → G`. -/
theorem fiber_tile_coTile_iff {G : Type*} [AddCommGroup G] [Fintype G] (A : Set (ℤ × G)) :
    let F : Finset (ℤ × G) := ({1} : Finset ℤ) ×ˢ (Finset.univ : Finset G)
    IsCoTile (F : Set (ℤ × G)) A ↔ ∃ g : ℤ → G, A = {(n, g n) | n : ℤ} := by
  intro F; rw [isCoTile_coe_iff_existsUnique_mem]; refine ⟨fun h ↦ ?_, fun ⟨g, hgA⟩ x ↦ ?_⟩
  · have huniq_fiber : ∀ n : ℤ, ∃! b : G, (n, b) ∈ A := fun n ↦ by
      obtain ⟨⟨k, y⟩, ⟨hyF, hmem⟩, huniq⟩ := h (n + 1, 0)
      have hk1 : k = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hyF).1; subst hk1
      refine ⟨-y, by simpa using hmem, fun b hb ↦ ?_⟩
      have heq := huniq (1, -b) ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 1,
        Finset.mem_univ _⟩, by simpa using hb⟩
      have hyb : -b = y := congrArg Prod.snd heq; rw [← hyb, neg_neg]
    choose g hg hg_uniq using huniq_fiber
    refine ⟨g, ?_⟩; ext ⟨n, b⟩; change (n, b) ∈ A ↔ ∃ m : ℤ, (m, g m) = (n, b)
    simp only [Prod.mk.injEq]
    exact ⟨fun hnb ↦ ⟨n, rfl, (hg_uniq n b hnb).symm⟩, fun ⟨m, hm, hb⟩ ↦ hm ▸ hb ▸ hg m⟩
  · subst hgA
    refine ⟨(1, x.2 - g (x.1 - 1)), ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self 1,
       Finset.mem_univ _⟩, ⟨x.1 - 1, by ext <;> simp⟩⟩, ?_⟩
    rintro ⟨k, y⟩ ⟨hyF, ⟨m, hm⟩⟩
    have hk1 : k = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hyF).1; subst hk1
    have hm1 : m = x.1 - 1 := congrArg Prod.fst hm
    have hm2 : g m = x.2 - y := congrArg Prod.snd hm
    subst hm1; ext <;> [rfl; (dsimp only; rw [hm2]; abel)]
/-- When `G` is a finite nontrivial additive abelian group, the fiber tile `{1} × G` in `ℤ × G`
admits a co-tile that is not `1`-periodic. -/
theorem exists_nonperiodic_coTile_int_prod_finite {G : Type*} [AddCommGroup G] [Fintype G]
    [Nontrivial G] :
    let F : Finset (ℤ × G) := ({1} : Finset ℤ) ×ˢ (Finset.univ : Finset G)
    ∃ A : Set (ℤ × G), IsCoTile (F : Set (ℤ × G)) A ∧ ¬ IsKPeriodicSet 1 A := by
  classical
  intro F; obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  let g : ℤ → G := fun n ↦ if n = 0 then g₀ else 0; let A : Set (ℤ × G) := {(n, g n) | n : ℤ}
  refine ⟨A, (fiber_tile_coTile_iff A).mpr ⟨g, rfl⟩, ?_⟩; rintro ⟨L, hrank, hper⟩
  have hex_nz : ∃ v ∈ L, v.1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun v : L ↦ v.1.2) := fun x y h ↦
      Subtype.ext (Prod.ext (by rw [hall x.1 x.2, hall y.1 y.2]) h)
    have _ : Finite L := Finite.of_injective _ hinj
    have hrank0 : Module.rank ℤ L = 0 := by
      rw [Module.rank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
      exact isAddTorsion_of_finite
    rw [hrank0] at hrank; simp at hrank
  obtain ⟨v, hvL, hv1⟩ := hex_nz
  obtain ⟨k, hk_pos, hkv2⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isAddTorsion_of_finite v.2)
  have hk_ne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk_pos.ne'
  have hwL : k • v ∈ L := nsmul_mem hvL k; have hw2 : (k • v).2 = 0 := hkv2
  have hw1 : (k • v).1 ≠ 0 := by
    change k • v.1 ≠ 0; rw [nsmul_eq_mul]; exact mul_ne_zero hk_ne hv1
  have h0A : ((0 : ℤ), g₀) ∈ A := ⟨0, by simp [g]⟩
  obtain ⟨n, hn⟩ := (add_coe_eq_self_iff.mp hper _ _ hwL).mpr h0A
  have hn1 : n = (k • v).1 := by simpa using congrArg Prod.fst hn
  have hn2 : g n = g₀ := by simpa [hw2] using congrArg Prod.snd hn
  rw [hn1] at hn2; simp only [g, hw1, ↓reduceIte] at hn2; exact hg₀ hn2.symm
end IndependentAndRankD
/-! ### 4. Convolution invertibility on `ℤ / pℤ` and Newman's theorem on `ℤ × (ℤ / pℤ)` -/
section ZModPrimeAndNewman
/-- Every nonempty proper subset `F₀ ⊂ ZMod p` (`p` prime) has a rational convolution inverse
`g : ZMod p → ℚ` satisfying `1_{F₀} * g = δ_0` and `g * 1_{F₀} = δ_0`. -/
theorem exists_conv_inv_zmod_prime {p : ℕ} [Fact p.Prime] {F₀ : Finset (ZMod p)}
    (hF₀_ne : F₀.Nonempty) (hF₀_proper : F₀ ≠ Finset.univ) :
    ∃ g : ZMod p → ℚ, finsetIndConv F₀ g = Pi.single 0 1 ∧
      finitelySupportedConv g (Set.indicator (F₀ : Set (ZMod p)) (1 : ZMod p → ℚ)) =
        Pi.single 0 1 := by
  classical
  have hp : p.Prime := Fact.out
  let P : Polynomial ℚ := ∑ a ∈ F₀, Polynomial.X ^ a.val
  have hP_aeval1 : Polynomial.aeval (1 : ℚ) P = (F₀.card : ℚ) := by simp [P]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have hc : (F₀.card : ℚ) = 0 := by simpa [h0] using hP_aeval1.symm
    exact (Finset.card_pos.mpr hF₀_ne).ne' (Nat.cast_injective hc)
  have hcop_X1 : IsCoprime P (Polynomial.X - 1) := by
    have hcop' : IsCoprime (Polynomial.X - Polynomial.C (1 : ℚ)) P :=
      (Polynomial.irreducible_X_sub_C (1 : ℚ)).coprime_iff_not_dvd.mpr fun ⟨Q, hQ⟩ ↦ by
        have hc : (F₀.card : ℚ) = 0 := by
          simpa [hP_aeval1] using congrArg (Polynomial.aeval (1 : ℚ)) hQ
        exact (Finset.card_pos.mpr hF₀_ne).ne' (Nat.cast_injective hc)
    simpa using hcop'.symm
  have hP_coeff : ∀ a : ZMod p, P.coeff a.val = if a ∈ F₀ then 1 else 0 := fun a ↦ by
    rw [← Polynomial.lcoeff_apply a.val, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]; split_ifs with ha
    · rw [Finset.sum_eq_single a (fun b _ hba ↦ ite_eq_right_iff.mpr fun hv ↦
        (hba (ZMod.val_injective p hv.symm)).elim) (fun h ↦ (h ha).elim)]; simp
    · exact Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun hv ↦
        (ha (by rwa [ZMod.val_injective p hv])).elim
  have hP_deg : P.natDegree ≤ p - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ by
    rw [← Polynomial.lcoeff_apply N, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun hv ↦ by have := a.val_lt; omega
  have hcop_cyc : IsCoprime P (Polynomial.cyclotomic p ℚ) := by
    have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hp.pos
    refine (hirr.coprime_iff_not_dvd.mpr fun ⟨R, hR⟩ ↦ ?_).symm
    have hR_ne0 : R ≠ 0 := fun h0 ↦ hP_ne0 (by rw [hR, h0, mul_zero])
    have hcyc_deg : (Polynomial.cyclotomic p ℚ).natDegree = p - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    have hdeg_eq : (p - 1) + R.natDegree = P.natDegree := by
      rw [← hcyc_deg, ← Polynomial.natDegree_mul hirr.ne_zero hR_ne0, ← hR]
    have hR_deg0 : R.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg0, Polynomial.cyclotomic_prime ℚ p] at hR
    have hcoeff_const : ∀ a : ZMod p, P.coeff a.val = R.coeff 0 := fun a ↦ by
      rw [hR, Polynomial.coeff_mul_C, ← Polynomial.lcoeff_apply a.val, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single a.val (fun j _ hja ↦ by simp [hja.symm])
        (fun h ↦ (h (Finset.mem_range.mpr a.val_lt)).elim)]; simp
    obtain ⟨a₁, ha₁⟩ := hF₀_ne
    have hnot_univ : ∃ a₂ : ZMod p, a₂ ∉ F₀ := by
      by_contra hall; push Not at hall; exact hF₀_proper (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨a₂, ha₂⟩ := hnot_univ
    have hc1 : R.coeff 0 = 1 := by simpa [ha₁] using (hcoeff_const a₁).symm.trans (hP_coeff a₁)
    have hc0 : R.coeff 0 = 0 := by simpa [ha₂] using (hcoeff_const a₂).symm.trans (hP_coeff a₂)
    linarith
  have hcop_Xp : IsCoprime P (Polynomial.X ^ p - 1) := by
    rw [← Polynomial.cyclotomic_prime_mul_X_sub_one ℚ p]; exact hcop_cyc.mul_right hcop_X1
  obtain ⟨Q₁, Q₂, hbez⟩ := hcop_Xp
  let T : Module.End ℚ (ZMod p → ℚ) :=
    { toFun := fun h x ↦ h (x - 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hT_pow : ∀ (n : ℕ) (h : ZMod p → ℚ) (x : ZMod p),
      ((T ^ n) h) x = h (x - (n : ZMod p)) := fun n ↦ by
    induction n with
    | zero => intro h x; simp [one_apply_eq_self]
    | succ n ih =>
      intro h x; rw [pow_succ', mul_apply_eq_comp]
      change ((T ^ n) h) (x - 1) = h (x - ((n + 1 : ℕ) : ZMod p))
      rw [ih]; congr 1; push_cast; ring
  have hTp : T ^ p = 1 := LinearMap.ext fun h ↦ funext fun x ↦ by
    rw [hT_pow, ZMod.natCast_self, sub_zero, one_apply_eq_self]
  have haeval_Xp : Polynomial.aeval T (Polynomial.X ^ p - 1 : Polynomial ℚ) = 0 := by
    simp [map_sub, map_pow, hTp]
  have haeval_mul : Polynomial.aeval T P * Polynomial.aeval T Q₁ = 1 := by
    rw [← map_mul, mul_comm P Q₁]
    simpa [map_add, map_mul, haeval_Xp] using congrArg (Polynomial.aeval T) hbez
  let g : ZMod p → ℚ := (Polynomial.aeval T Q₁) (Pi.single 0 1)
  have hconv1 : finsetIndConv F₀ g = Pi.single 0 1 := by
    have happ : (Polynomial.aeval T P) g = Pi.single 0 1 := by
      change (Polynomial.aeval T P * Polynomial.aeval T Q₁) (Pi.single 0 1) = Pi.single 0 1
      rw [haeval_mul, one_apply_eq_self]
    ext x; rw [← happ, finsetIndConv_apply]
    simp only [P, map_sum, map_pow, Polynomial.aeval_X, LinearMap.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hT_pow, ZMod.natCast_zmod_val]
  refine ⟨g, hconv1, ?_⟩
  ext x; rw [← hconv1, finsetIndConv_apply,
    finitelySupportedConv_eq_sum_of_support_subset (F := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  have hbij : (∑ y : ZMod p, g y * Set.indicator (F₀ : Set (ZMod p)) (1 : ZMod p → ℚ) (x - y)) =
      ∑ a : ZMod p, if a ∈ F₀ then g (x - a) else 0 :=
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ by
      dsimp [Equiv.subLeft]; by_cases hmem : x - y ∈ F₀ <;> simp [hmem]
  rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
/-- **Newman's theorem on `ℤ`**: every co-tile of a finite subset `F ⊆ ℤ` is `1`-periodic. -/
theorem newman_int {F : Finset ℤ} {A : Set ℤ} (hA : IsCoTile (F : Set ℤ) A) :
    IsKPeriodicSet 1 A := by
  have _ : AddGroup.FG ℤ := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hrankZ : Module.rank ℤ ℤ = ((1 : ℕ) : Cardinal) := by simp
  obtain ⟨⟨⟨f₀, hf₀⟩, _⟩, _, _⟩ := (isCoTile_iff_existsUnique.mp hA) 0
  let F' : Finset ℤ := F.image (· + -f₀)
  have h0F' : (0 : ℤ) ∈ F' := Finset.mem_image.mpr ⟨f₀, Finset.mem_coe.mp hf₀, add_neg_cancel f₀⟩
  have hA' : IsCoTile (F' : Set ℤ) A := isCoTile_image_add hA (-f₀)
  have hInd : IsIndependentTileTuple (fun _ : Fin 1 ↦ F') :=
    isIndependentTileTuple_iff.mpr ⟨fun _ ↦ h0F', fun v hv ↦
      Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i; rw [Fin.sum_univ_one] at hc
        exact (smul_eq_zero.mp hc).resolve_right (mem_puncturedTile_iff.mp (hv 0)).2⟩
  exact (rank_d_groups_independent_coTile_finite_orbit hrankZ hInd
    (isJointCoTile_iff.mpr fun _ ↦ hA')).2.1
/-- For any finite subset `F_tilde ⊆ ℤ`, the co-tiles of `F_tilde × (ℤ / pℤ)` in
`ℤ × (ℤ / pℤ)` are precisely the partial graphs `{(n, g n) | n ∈ A_tilde}` over co-tiles `A_tilde`
of `F_tilde` in `ℤ` (each of which is `1`-periodic by Newman's theorem). -/
theorem coTile_prod_univ_iff {p : ℕ} [NeZero p] (F_tilde : Finset ℤ) (A : Set (ℤ × ZMod p)) :
    IsCoTile (((F_tilde ×ˢ (Finset.univ : Finset (ZMod p)) : Finset (ℤ × ZMod p)) :
      Set (ℤ × ZMod p))) A ↔
      ∃ (A_tilde : Set ℤ) (g : ℤ → ZMod p),
        IsCoTile (F_tilde : Set ℤ) A_tilde ∧ IsKPeriodicSet 1 A_tilde ∧
        A = {x : ℤ × ZMod p | x.1 ∈ A_tilde ∧ x.2 = g x.1} := by
  classical
  let F : Finset (ℤ × ZMod p) := F_tilde ×ˢ Finset.univ
  refine ⟨fun hA ↦ ?_, fun ⟨A_tilde, g, hAt, _, hA_eq⟩ ↦ ?_⟩
  · obtain ⟨⟨⟨⟨k₀, _⟩, hk₀F⟩, _⟩, _, _⟩ := (isCoTile_iff_existsUnique.mp hA) 0
    have hk₀ : k₀ ∈ F_tilde := (Finset.mem_product.mp (Finset.mem_coe.mp hk₀F)).1
    have hat_most_one : ∀ (n : ℤ) {b₁ b₂ : ZMod p}, (n, b₁) ∈ A → (n, b₂) ∈ A → b₁ = b₂ :=
      fun n {b₁ b₂} hb₁ hb₂ ↦ by
        obtain ⟨_, _, huniq⟩ := (isCoTile_coe_iff_existsUnique_mem.mp hA) (n + k₀, 0)
        have h1 : (k₀, -b₁) ∈ F ∧ (n + k₀, (0 : ZMod p)) - (k₀, -b₁) ∈ A :=
          ⟨Finset.mem_product.mpr ⟨hk₀, Finset.mem_univ _⟩, by simpa using hb₁⟩
        have h2 : (k₀, -b₂) ∈ F ∧ (n + k₀, (0 : ZMod p)) - (k₀, -b₂) ∈ A :=
          ⟨Finset.mem_product.mpr ⟨hk₀, Finset.mem_univ _⟩, by simpa using hb₂⟩
        exact neg_injective (congrArg Prod.snd ((huniq _ h1).trans (huniq _ h2).symm))
    let A_tilde : Set ℤ := {n : ℤ | ∃ b : ZMod p, (n, b) ∈ A}
    let g : ℤ → ZMod p := fun n ↦ if h : ∃ b : ZMod p, (n, b) ∈ A then h.choose else 0
    have hA_eq : A = {x : ℤ × ZMod p | x.1 ∈ A_tilde ∧ x.2 = g x.1} := by
      ext ⟨n, b⟩; change (n, b) ∈ A ↔ (∃ c : ZMod p, (n, c) ∈ A) ∧ b = g n
      refine ⟨fun hnb ↦ ?_, fun ⟨hn, hb⟩ ↦ ?_⟩
      · have hex : ∃ c : ZMod p, (n, c) ∈ A := ⟨b, hnb⟩
        refine ⟨hex, ?_⟩; simp only [g, hex, ↓reduceDIte]
        exact hat_most_one n hnb hex.choose_spec
      · simp only [g, hn, ↓reduceDIte] at hb; rw [hb]; exact hn.choose_spec
    have hAt : IsCoTile (F_tilde : Set ℤ) A_tilde := by
      rw [isCoTile_coe_iff_existsUnique_mem]; intro m
      obtain ⟨⟨k, y⟩, ⟨hkyF, hmem⟩, huniq⟩ := (isCoTile_coe_iff_existsUnique_mem.mp hA) (m, 0)
      refine ⟨k, ⟨(Finset.mem_product.mp hkyF).1, ⟨-y, by simpa using hmem⟩⟩,
        fun k' ⟨hk', ⟨b', hb'⟩⟩ ↦ congrArg Prod.fst <| huniq (k', -b')
          ⟨Finset.mem_product.mpr ⟨hk', Finset.mem_univ _⟩, by simpa using hb'⟩⟩
    exact ⟨A_tilde, g, hAt, newman_int hAt, hA_eq⟩
  · subst hA_eq; rw [isCoTile_coe_iff_existsUnique_mem]; intro ⟨m, z⟩
    obtain ⟨k, ⟨hk, hmk⟩, huniq⟩ := (isCoTile_coe_iff_existsUnique_mem.mp hAt) m
    refine ⟨(k, z - g (m - k)), ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩,
      ⟨hmk, by simp⟩⟩, ?_⟩
    rintro ⟨k', y'⟩ ⟨hk'F, hmk', hy'⟩
    have hk_eq : k' = k := huniq k' ⟨(Finset.mem_product.mp hk'F).1, hmk'⟩
    subst hk_eq; ext <;> [rfl; skip]
    simp only [Prod.fst_sub, Prod.snd_sub] at hy'; dsimp; rw [← hy']; ring
private theorem isOfFinAddOrder_int_prod_zmod_iff {p : ℕ} [NeZero p] (x : ℤ × ZMod p) :
    IsOfFinAddOrder x ↔ x.1 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    have h1 : n • x.1 = 0 := congrArg Prod.fst hnx; rw [nsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  · refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, Nat.pos_of_ne_zero (NeZero.ne p), ?_⟩
    ext <;> [simp [hx0]; simp [nsmul_eq_mul]]
/-- **Characterization of co-tiles in `ℤ × (ℤ / pℤ)`**:
for any prime `p` and finite subset `F ⊆ ℤ × ZMod p`, either every co-tile of `F` is `1`-periodic,
or `F = F_tilde × (ℤ / pℤ)` for some finite subset `F_tilde ⊆ ℤ` and every co-tile of `F` is a
fiberwise selection over a `1`-periodic co-tile `A_tilde` of `F_tilde` in `ℤ`. -/
theorem newman_int_prod_zmod_prime {p : ℕ} [Fact p.Prime] (F : Finset (ℤ × ZMod p)) :
    (∀ A : Set (ℤ × ZMod p), IsCoTile (F : Set (ℤ × ZMod p)) A → IsKPeriodicSet 1 A) ∨
      ∃ F_tilde : Finset ℤ,
        (F : Set (ℤ × ZMod p)) = (F_tilde : Set ℤ) ×ˢ Set.univ ∧
        ∀ A : Set (ℤ × ZMod p), IsCoTile (F : Set (ℤ × ZMod p)) A →
          ∃ (A_tilde : Set ℤ) (g : ℤ → ZMod p),
            IsCoTile (F_tilde : Set ℤ) A_tilde ∧ IsKPeriodicSet 1 A_tilde ∧
            A = {x : ℤ × ZMod p | x.1 ∈ A_tilde ∧ x.2 = g x.1} := by
  classical
  have hp : p.Prime := Fact.out
  let slice : ℤ → Finset (ZMod p) := fun n ↦ Finset.univ.filter fun y ↦ (n, y) ∈ F
  by_cases hfull : ∀ n : ℤ, slice n = ∅ ∨ slice n = Finset.univ
  · have hF_eq : F = (F.image Prod.fst) ×ˢ (Finset.univ : Finset (ZMod p)) := by
      ext ⟨n, y⟩; simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
      refine ⟨fun h ↦ ⟨(n, y), h, rfl⟩, fun ⟨⟨n', y₀⟩, hy₀F, hn'⟩ ↦ ?_⟩; subst hn'
      have hne : slice n' ≠ ∅ := Finset.nonempty_iff_ne_empty.mp
        ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀F⟩⟩
      exact (Finset.mem_filter.mp
        (show y ∈ slice n' from ((hfull n').resolve_left hne) ▸ Finset.mem_univ y)).2
    refine Or.inr ⟨F.image Prod.fst, ?_, fun A hA ↦
      (coTile_prod_univ_iff (F.image Prod.fst) A).mp (hF_eq ▸ hA)⟩
    conv_lhs => rw [hF_eq]
    ext ⟨n, y⟩; simp
  · refine Or.inl fun A hA ↦ ?_
    push Not at hfull; obtain ⟨n₀, ⟨b₀, hb₀_sl⟩, hn₀_ne_univ⟩ := hfull
    have hb₀F : (n₀, b₀) ∈ F := (Finset.mem_filter.mp hb₀_sl).2
    let F' : Finset (ℤ × ZMod p) := F.image (· + -(n₀, b₀))
    have h0F' : (0 : ℤ × ZMod p) ∈ F' :=
      Finset.mem_image.mpr ⟨(n₀, b₀), hb₀F, add_neg_cancel (n₀, b₀)⟩
    have hA' : IsCoTile (F' : Set (ℤ × ZMod p)) A := isCoTile_image_add hA (-(n₀, b₀))
    let F₀ : Finset (ZMod p) := Finset.univ.filter fun y ↦ ((0 : ℤ), y) ∈ F'
    have hF₀_ne : F₀.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0F'⟩⟩
    have hF₀_proper : F₀ ≠ Finset.univ := fun huniv ↦ hn₀_ne_univ <|
      Finset.eq_univ_iff_forall.mpr fun y ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        have hy0 : (y - b₀) ∈ F₀ := huniv ▸ Finset.mem_univ (y - b₀)
        obtain ⟨⟨m, z⟩, hmzF, hmz_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy0).2
        have hm : m = n₀ := by have := congrArg Prod.fst hmz_eq; dsimp at this; omega
        have hz : z = y := by
          have h2 : z + -b₀ = y - b₀ := congrArg Prod.snd hmz_eq
          rw [← sub_eq_add_neg] at h2; linear_combination h2
        subst hm hz; exact hmzF⟩
    have htor_eq : torsionPart F' = ({0} : Finset ℤ) ×ˢ F₀ := by
      ext ⟨m, y⟩
      simp only [mem_torsionPart_iff, isOfFinAddOrder_int_prod_zmod_iff, Finset.mem_product,
        Finset.mem_singleton, F₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hmem, hm0⟩ ↦ ⟨hm0, hm0 ▸ hmem⟩, fun ⟨hm0, hmem⟩ ↦ ⟨hm0 ▸ hmem, hm0⟩⟩
    let f : ℤ × ZMod p → ℤ := Set.indicator A (1 : (ℤ × ZMod p) → ℤ)
    have hbdd := isBounded_range_indicator_int A
    have hconv : finsetIndConv F' f = 1 :=
      (isCoTile_coe_iff_finsetIndConv_int_eq_one F' A).mp hA'
    obtain ⟨φ, _, hdec, hstab, _⟩ := structure_theorem_countable_abelian_single h0F' hbdd hconv
    let q : ℕ := primeProdLe (intRangeDiam f hbdd * F'.card) * torsionOrderProd F'
    have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr <|
      Nat.mul_ne_zero (primeProdLe_ne_zero _) (torsionOrderProd_ne_zero F')
    have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    let M : ℤ := (p : ℤ) * (q : ℤ) * ∏ u ∈ nonTorsionPart F', u.1
    have hM_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero hp_ne hq_ne) <|
      Finset.prod_ne_zero_iff.mpr fun u hu hu0 ↦
        (mem_nonTorsionPart_iff.mp hu).2 ((isOfFinAddOrder_int_prod_zmod_iff u).mpr hu0)
    have hM_stab_φ : ∀ u ∈ nonTorsionPart F', (M, (0 : ZMod p)) ∈ funcStabilizer (φ u) :=
      fun u hu ↦ by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : ℤ × ZMod p ↦ v.1) hu
        have hmult : (M, (0 : ZMod p)) = ((p : ℤ) * c) • ((q : ℤ) • u) := Prod.ext
          (by dsimp [M]; rw [hc]; ring)
          (by change (0 : ZMod p) = ((p : ℤ) * c) • ((q : ℤ) • u.2); simp [zsmul_eq_mul])
        rw [hmult]; exact zsmul_mem (hstab u) ((p : ℤ) * c)
    let H : ℤ × ZMod p → ℤ := finsetIndConv (torsionPart F') f
    have hM_stab_H : (M, (0 : ZMod p)) ∈ funcStabilizer H := by
      rw [mem_funcStabilizer_iff]; intro w; refine Int.cast_injective (α := ℝ) ?_
      have hcast : ∀ x : ℤ × ZMod p, (H x : ℝ) =
          finsetIndConv (torsionPart F') (fun z ↦ (f z : ℝ)) x :=
        fun x ↦ by simp [H, finsetIndConv_apply]
      rw [hcast, hcast, hdec]; dsimp only; congr 1
      exact Finset.sum_congr rfl fun u hu ↦ (mem_funcStabilizer_iff.mp (hM_stab_φ u hu)) w
    obtain ⟨g_inv, hg_inv, _⟩ := exists_conv_inv_zmod_prime hF₀_ne hF₀_proper
    have hf_rec : ∀ (n : ℤ) (z : ZMod p),
        (f (n, z) : ℚ) = ∑ y : ZMod p, g_inv y * (H (n, z - y) : ℚ) := fun n z ↦ by
      have hH_val : ∀ b : ZMod p, (H (n, b) : ℚ) = ∑ a ∈ F₀, (f (n, b - a) : ℚ) := fun b ↦ by
        simp only [H, htor_eq, finsetIndConv_apply, Int.cast_sum]
        rw [Finset.sum_product, Finset.sum_singleton]
        exact Finset.sum_congr rfl fun a _ ↦ by congr 2; ext <;> simp
      simp_rw [hH_val, Finset.mul_sum]; rw [Finset.sum_comm]
      have hsub_sum : ∑ a ∈ F₀, ∑ y : ZMod p, g_inv y * (f (n, z - y - a) : ℚ) =
          ∑ a ∈ F₀, ∑ w : ZMod p, g_inv (w - a) * (f (n, z - w) : ℚ) :=
        Finset.sum_congr rfl fun a _ ↦ Fintype.sum_equiv (Equiv.addRight a) _ _ fun y ↦ by
          simp [sub_add_eq_sub_sub]
      rw [hsub_sum, Finset.sum_comm]
      have hinner : ∀ w : ZMod p, (∑ a ∈ F₀, g_inv (w - a) * (f (n, z - w) : ℚ)) =
          finsetIndConv F₀ g_inv w * (f (n, z - w) : ℚ) :=
        fun w ↦ by rw [← Finset.sum_mul, finsetIndConv_apply]
      simp_rw [hinner, hg_inv]
      rw [Finset.sum_eq_single (0 : ZMod p) (fun w _ hw0 ↦ by simp [Pi.single_eq_of_ne hw0])
        (fun h ↦ (h (Finset.mem_univ 0)).elim)]; simp
    have hM_stab_f : (M, (0 : ZMod p)) ∈ funcStabilizer f := by
      rw [mem_funcStabilizer_iff]; intro ⟨n, z⟩; refine Int.cast_injective (α := ℚ) ?_
      change (f (n + M, z + 0) : ℚ) = (f (n, z) : ℚ); rw [add_zero, hf_rec (n + M) z, hf_rec n z]
      refine Finset.sum_congr rfl fun y _ ↦ congrArg (g_inv y * ·) ?_
      simpa using congrArg (Int.cast (R := ℚ)) ((mem_funcStabilizer_iff.mp hM_stab_H) (n, z - y))
    rw [isKPeriodicSet_iff_isKPeriodicFunc_indicator, isKPeriodicFunc_iff_exists_subgroup]
    let L : AddSubgroup (ℤ × ZMod p) :=
      AddSubgroup.closure (Set.range fun _ : Fin 1 ↦ ((1 : ℕ) : ℤ) • (M, (0 : ZMod p)))
    have hL_rank : ((1 : ℕ) : Cardinal) ≤ Module.rank ℤ L := by
      have hlin : LinearIndependent ℤ (fun _ : Fin 1 ↦ (M, (0 : ZMod p))) :=
        Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
          fin_cases i; rw [Fin.sum_univ_one] at hc
          exact (mul_eq_zero.mp (by simpa using congrArg Prod.fst hc : c 0 * M = 0)).resolve_right
            hM_ne
      rw [rank_closure_smul_eq_of_linearIndependent Nat.one_ne_zero hlin]
    refine ⟨L, hL_rank, (AddSubgroup.closure_le _).mpr ?_⟩
    rintro _ ⟨_, rfl⟩; simpa using hM_stab_f

end ZModPrimeAndNewman

end Papers.arxiv_2301_11255
