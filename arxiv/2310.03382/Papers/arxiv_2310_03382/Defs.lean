module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Elsholtz, Jakob Führer, Erik
   Füredi, Benedek Kovács, Péter Pál Pach, Dániel Gábor Simon, Nóra Velich, "Maximal
   line-free sets in $\mathbb{F}_p^n$", arXiv:2310.03382, https://arxiv.org/abs/2310.03382, DOI:
   https://doi.org/10.1007/s10998-024-00617-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.CapSet
public import PaperLib.Combinatorics.Design.AffineBlocking.Defs
public import PaperLib.Combinatorics.Design.AffineBlocking.LineFree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Subadditive
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Paper Bridges, Layers, and Asymptotic Base for Progression-Free Sets in $\mathbb{F}_p^n$

Paper-specific helper lemmas built over canonical `AffineBlocking.IsAPFree` and
`AffineBlocking.maxAPFreeCard`, including the `CapSet` bridge, `(p - 1)`-AP-free secant
equivalence, modular intervals `zmodInterval`, three-dimensional layers `layer3D`, the
Aleksanyan–Papikian pencil bound, product supermultiplicativity, and Fekete convergence of
$\alpha_p = \lim_{n \to \infty} r_p(\mathbb{F}_p^n)^{1/n}$ for `arXiv:2310.03382` under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03382

open PaperLib.AffineBlocking

/-- Prime instance for `5` scoped to this paper's concrete evaluations. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Prime instance for `7` scoped to this paper's concrete evaluations. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Every singleton `{x}` is `k`-progression-free for `k ≥ 2`. -/
theorem isAPFree_singleton {V : Type*} [AddCommGroup V] {k : ℕ} (hk : 2 ≤ k) (x : V) :
    IsAPFree k ({x} : Set V) := by
  intro a d hd hap
  have h0 : a = x := by simpa using hap ⟨0, by omega⟩
  have h1 : a + d = x := by simpa using hap ⟨1, hk⟩
  exact hd (add_left_cancel (by rw [h1, h0, add_zero] : a + d = a + 0))

/-- Preimage of a `k`-AP-free set under an injective affine map is `k`-AP-free. -/
theorem isAPFree_preimage_affine_injective {p m n k : ℕ} [NeZero p]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree k (S : Set (Fin n → ZMod p)))
    (φ : (Fin m → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p)) (hφ : Function.Injective φ) :
    IsAPFree k
      ((Finset.univ.filter (fun x ↦ φ x ∈ S) : Finset (Fin m → ZMod p)) :
        Set (Fin m → ZMod p)) := by
  intro a d hd hap
  have hfd : φ.linear d ≠ 0 := by
    intro h0
    apply hd (hφ ?_)
    have hmap := φ.map_vadd (0 : Fin m → ZMod p) d
    rw [vadd_eq_add, add_zero, vadd_eq_add, h0, zero_add] at hmap
    exact hmap
  apply hS (φ a) (φ.linear d) hfd
  intro i
  have hi := hap i
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hpt : φ (a + (i : ℕ) • d) = φ a + (i : ℕ) • φ.linear d := by
    calc φ (a + (i : ℕ) • d) = φ ((i : ℕ) • d +ᵥ a) := by rw [vadd_eq_add, add_comm]
      _ = φ.linear ((i : ℕ) • d) +ᵥ φ a := φ.map_vadd a ((i : ℕ) • d)
      _ = φ a + (i : ℕ) • φ.linear d := by rw [vadd_eq_add, add_comm, map_nsmul]
  exact hpt ▸ hi

/-- For `p = k = 3`, `3`-progression-freeness in `(Fin n → ZMod 3)` coincides with `IsCapSet`. -/
theorem isAPFree_three_iff_isCapSet {n : ℕ} (S : Finset (Fin n → ZMod 3)) :
    IsAPFree 3 (S : Set (Fin n → ZMod 3)) ↔ S.IsCapSet := by
  rw [isAPFree_three_zmod3_iff, Finset.isCapSet_iff]
  refine ⟨fun h x hx y hy z hz hsum ↦ ?_, fun h a ha b hb c hc hab hsum ↦ ?_⟩
  · by_cases hxy : x = y
    · refine ⟨hxy, funext fun j ↦ ?_⟩
      have hj := congr_fun hsum j
      rw [hxy] at hj
      exact (by decide : ∀ u w : ZMod 3, u + u + w = 0 → u = w) (y j) (z j) hj
    · exact (h x hx y hy z hz hxy hsum).elim
  · exact hab (h a ha b hb c hc hsum).1

/-- For prime `p ≥ 3`, `IsAPFree (p - 1) S` iff every affine line has `≤ p - 2` points of `S`. -/
theorem isAPFree_pred_prime_iff_forall_affineLine_ncard_le {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {S : Finset (Fin n → ZMod p)} :
    IsAPFree (p - 1) (S : Set (Fin n → ZMod p)) ↔
      ∀ L : AffineSubspace (ZMod p) (Fin n → ZMod p), IsAffineLine (ZMod p) L →
        Set.ncard ((L : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) ≤ p - 2 := by
  refine ⟨fun hS L hL ↦ ?_, fun hlines a b hb hap ↦ ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := hL.exists_eq_affineLineParam
    let f : ZMod p → Fin n → ZMod p := fun c ↦ a + c • b
    have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
      have hsub : (c₁ - c₂) • b = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hb)
    let T : Finset (ZMod p) := Finset.univ.filter (fun c ↦ f c ∈ S)
    have h_img : f '' (T : Set (ZMod p)) =
        (affineLineParam (ZMod p) a b : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p)) := by
      ext x; refine ⟨?_, ?_⟩
      · rintro ⟨c, hcT, rfl⟩
        refine ⟨?_, by simpa [T] using hcT⟩
        rw [SetLike.mem_coe, mem_affineLineParam_iff]
        exact ⟨c, rfl⟩
      · rintro ⟨hxL, hxS⟩
        rw [SetLike.mem_coe, mem_affineLineParam_iff] at hxL
        obtain ⟨c, rfl⟩ := hxL
        exact ⟨c, by simpa [T] using hxS, rfl⟩
    rw [← h_img, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset]
    by_contra! hgt
    have hcompl : Tᶜ.card ≤ 1 := by
      have htot := Finset.card_add_card_compl T; rw [ZMod.card p] at htot; omega
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ZMod p, ∀ c : ZMod p, c ≠ c₀ → c ∈ T := by
      rcases Finset.eq_empty_or_nonempty Tᶜ with hemp | ⟨c₀, hc₀⟩
      · refine ⟨0, fun c _ ↦ ?_⟩
        by_contra hcT; exact absurd (Finset.mem_compl.mpr hcT) (by simp [hemp])
      · refine ⟨c₀, fun c hne ↦ ?_⟩
        by_contra hcT
        have hpair : ({c, c₀} : Finset (ZMod p)) ⊆ Tᶜ := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_compl.mpr hcT
          · exact (Finset.mem_singleton.mp hz') ▸ hc₀
        have h2 : 2 ≤ Tᶜ.card := by
          have := Finset.card_le_card hpair; rwa [Finset.card_pair hne] at this
        omega
    refine hS (a + (c₀ + 1) • b) b hb fun i ↦ ?_
    have hmemT : c₀ + 1 + (i.val : ZMod p) ∈ T := by
      refine hc₀ _ fun heq ↦ ?_
      have hcast : ((i.val + 1 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination heq
      have hval : ((i.val + 1 : ℕ) : ZMod p).val = i.val + 1 :=
        ZMod.val_natCast_of_lt (by have := i.isLt; omega)
      rw [hcast, ZMod.val_zero] at hval; omega
    have hf_eq : f (c₀ + 1 + (i.val : ZMod p)) = a + (c₀ + 1) • b + (i : ℕ) • b := by
      simp [f, ← Nat.cast_smul_eq_nsmul (ZMod p), add_smul, add_assoc]
    exact hf_eq ▸ (Finset.mem_filter.mp hmemT).2
  · let g : Fin (p - 1) → Fin n → ZMod p := fun i ↦ a + (i : ℕ) • b
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hsub : (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) • b = 0 := by
        rw [sub_smul, sub_eq_zero, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        exact add_left_cancel hij
      rcases smul_eq_zero.mp hsub with hscalar | hb0
      · have hi := ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt (by omega : p - 1 ≤ p))
        have hj := ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt (by omega : p - 1 ≤ p))
        have hveq := congr_arg ZMod.val (sub_eq_zero.mp hscalar)
        exact Fin.ext (by omega)
      · exact (hb hb0).elim
    have hg_sub : Set.range g ⊆
        (affineLineParam (ZMod p) a b : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p)) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨?_, hap i⟩
      rw [SetLike.mem_coe, mem_affineLineParam_iff]
      exact ⟨(i : ℕ), by simp [g, Nat.cast_smul_eq_nsmul]⟩
    have hle := Set.ncard_le_ncard hg_sub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hbound := hlines (affineLineParam (ZMod p) a b) (isAffineLine_affineLineParam hb)
    omega

/-- The extremal function `maxAPFreeCard k n (ZMod p)` never exceeds `p ^ n`. -/
theorem maxAPFreeCard_le_pow {p n k : ℕ} [Fact p.Prime] :
    maxAPFreeCard k n (ZMod p) ≤ p ^ n := by
  rw [maxAPFreeCard_le_iff]
  intro S _
  exact S.card_le_univ.trans_eq (by simp)

/-- For prime `p`, `1 ≤ k`, and `n ≥ 1`, `maxAPFreeCard k n (ZMod p) < p ^ n`. -/
theorem maxAPFreeCard_lt_pow {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hn : 1 ≤ n) :
    maxAPFreeCard k n (ZMod p) < p ^ n := by
  obtain ⟨S, hS, hcard⟩ := maxAPFreeCard_spec hk n (ZMod p)
  rw [← hcard]
  have hb : (fun _ : Fin n ↦ (1 : ZMod p)) ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hn⟩)
  have hex : ∃ i : Fin k, 0 + (i : ℕ) • (fun _ : Fin n ↦ (1 : ZMod p)) ∉ S := by
    by_contra! hall
    exact hS 0 (fun _ ↦ 1) hb hall
  obtain ⟨i, hi⟩ := hex
  have hlt : S.card < (Finset.univ : Finset (Fin n → ZMod p)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ hi (huniv ▸ Finset.mem_univ _))
  simpa using hlt

/-- Every nonempty `d`-dimensional affine subspace admits an injective affine parametrization. -/
theorem exists_affineMap_injective_range_eq {p n d : ℕ} [Fact p.Prime]
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} (hH : (H : Set (Fin n → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = d) :
    ∃ φ : (Fin d → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p),
      Function.Injective φ ∧ Set.range φ = (H : Set (Fin n → ZMod p)) := by
  obtain ⟨p₀, hp₀⟩ := hH
  let b := Module.finBasisOfFinrankEq (ZMod p) H.direction hdim
  let lin : (Fin d → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    H.direction.subtype.comp b.equivFun.symm.toLinearMap
  have hlin_inj : Function.Injective lin := Subtype.val_injective.comp b.equivFun.symm.injective
  let φ : (Fin d → ZMod p) →ᵃ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun x ↦ lin x + p₀, linear := lin
      map_vadd' := fun x v ↦ by simp [vadd_eq_add, map_add, add_left_comm, add_comm] }
  refine ⟨φ, fun x y hxy ↦ hlin_inj (add_right_cancel hxy), ?_⟩
  ext y; simp only [Set.mem_range, SetLike.mem_coe, φ, AffineMap.coe_mk]
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ y, vsub_eq_sub]
  refine ⟨?_, fun hy ↦ ⟨b.equivFun ⟨y - p₀, hy⟩, by simp [lin]⟩⟩
  rintro ⟨x, rfl⟩; simpa [add_sub_cancel_right, lin] using (b.equivFun.symm x).2

/-- Restricting a `k`-AP-free set `S` to a `d`-dimensional affine subspace `H` preserves size. -/
theorem exists_isAPFree_card_eq_filter_affineSubspace {p n k d : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree k (S : Set (Fin n → ZMod p)))
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} (hH : (H : Set (Fin n → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = d) [DecidablePred (· ∈ H)] :
    ∃ T : Finset (Fin d → ZMod p),
      IsAPFree k (T : Set (Fin d → ZMod p)) ∧ T.card = (S.filter (· ∈ H)).card := by
  obtain ⟨φ, hφ_inj, hφ_range⟩ := exists_affineMap_injective_range_eq hH hdim
  refine ⟨Finset.univ.filter (fun x ↦ φ x ∈ S),
    isAPFree_preimage_affine_injective hS φ hφ_inj, ?_⟩
  refine Finset.card_bij (fun x _ ↦ φ x) ?_ (fun _ _ _ _ hxy ↦ hφ_inj hxy) ?_
  · intro x hx
    have hxH : φ x ∈ H := by change φ x ∈ (H : Set _); rw [← hφ_range]; exact ⟨x, rfl⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, hxH⟩
  · intro y hy
    obtain ⟨hyS, hyH⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, rfl⟩ : y ∈ Set.range φ := hφ_range.symm ▸ hyH
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hyS⟩, rfl⟩

/-- Any `k`-AP-free set `S` meets a nonempty `d`-dimensional affine subspace in `≤ r_k(𝔽_p^d)`. -/
theorem card_inter_affineSubspace_le_maxAPFreeCard {p n k d : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree k (S : Set (Fin n → ZMod p)))
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} (hH : (H : Set (Fin n → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = d) [DecidablePred (· ∈ H)] :
    (S.filter (· ∈ H)).card ≤ maxAPFreeCard k d (ZMod p) := by
  obtain ⟨T, hT, hcard⟩ := exists_isAPFree_card_eq_filter_affineSubspace hS hH hdim
  exact hcard ▸ hT.card_le_maxAPFreeCard

/-- Set-cardinality form of the affine-subspace intersection bound for `k`-AP-free sets. -/
theorem ncard_inter_affineSubspace_le_maxAPFreeCard {p n k d : ℕ} [Fact p.Prime]
    {S : Finset (Fin n → ZMod p)} (hS : IsAPFree k (S : Set (Fin n → ZMod p)))
    {H : AffineSubspace (ZMod p) (Fin n → ZMod p)} (hH : (H : Set (Fin n → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = d) :
    Set.ncard ((H : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) ≤
      maxAPFreeCard k d (ZMod p) := by
  classical
  have heq : ((H : Set (Fin n → ZMod p)) ∩ (S : Set (Fin n → ZMod p))) =
      ((S.filter (· ∈ H) : Finset (Fin n → ZMod p)) : Set (Fin n → ZMod p)) := by
    ext x; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]; exact card_inter_affineSubspace_le_maxAPFreeCard hS hH hdim

/-- Slicing by coordinate `0` gives
`maxAPFreeCard k (n + 1) (ZMod p) ≤ p * maxAPFreeCard k n (ZMod p)`. -/
theorem maxAPFreeCard_succ_le_mul {p n k : ℕ} [Fact p.Prime] :
    maxAPFreeCard k (n + 1) (ZMod p) ≤ p * maxAPFreeCard k n (ZMod p) := by
  rw [maxAPFreeCard_le_iff]; intro S hS
  have hslice : ∀ c : ZMod p, (S.filter (fun y ↦ y 0 = c)).card ≤ maxAPFreeCard k n (ZMod p) := by
    intro c
    let lin : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n + 1) → ZMod p) :=
      { toFun := Fin.cons (α := fun _ ↦ ZMod p) 0
        map_add' := fun x y ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun r x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let φ : (Fin n → ZMod p) →ᵃ[ZMod p] (Fin (n + 1) → ZMod p) :=
      { toFun := Fin.cons (α := fun _ ↦ ZMod p) c, linear := lin
        map_vadd' := fun x v ↦ by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [lin, vadd_eq_add, add_comm] }
    have hT := isAPFree_preimage_affine_injective hS φ
      (Fin.cons_right_injective (α := fun _ ↦ ZMod p) c)
    have hcard_eq : (S.filter (fun y ↦ y 0 = c)).card =
        (Finset.univ.filter (fun x ↦ φ x ∈ S)).card := by
      refine Finset.card_bij (fun y _ ↦ Fin.tail y) ?_ ?_ ?_
      · intro y hy; obtain ⟨hyS, hy0⟩ := Finset.mem_filter.mp hy
        have hcons : φ (Fin.tail y) = y := by
          change Fin.cons c (Fin.tail y) = y; rw [← hy0, Fin.cons_self_tail]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons.symm ▸ hyS⟩
      · intro y₁ hy₁ y₂ hy₂ htail
        rw [← Fin.cons_self_tail y₁, ← Fin.cons_self_tail y₂,
          (Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2, htail]
      · intro x hx
        let y : Fin (n + 1) → ZMod p := Fin.cons (α := fun _ ↦ ZMod p) c x
        exact ⟨y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, by simp [y]⟩, by simp [y]⟩
    exact hcard_eq.trans_le hT.card_le_maxAPFreeCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Fin (n + 1) → ZMod p ↦ y 0) (s := S)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
  exact (Finset.sum_le_sum fun c _ ↦ hslice c).trans_eq (by simp)

/-- In dimension zero, `maxAPFreeCard k 0 (ZMod p) = 1` for `k ≥ 2`. -/
@[simp]
theorem maxAPFreeCard_zero {p k : ℕ} [Fact p.Prime] (hk2 : 2 ≤ k) :
    maxAPFreeCard k 0 (ZMod p) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using maxAPFreeCard_le_pow (p := p) (n := 0) (k := k)
  · have hsing : IsAPFree k (({0} : Finset (Fin 0 → ZMod p)) : Set (Fin 0 → ZMod p)) := by
      rw [Finset.coe_singleton]
      exact isAPFree_singleton hk2 (0 : Fin 0 → ZMod p)
    simpa using hsing.card_le_maxAPFreeCard

/-- The modular interval `[a, b]` inside `ZMod p`, given as the image of `Finset.Icc a b`. -/
def zmodInterval (p a b : ℕ) : Finset (ZMod p) := (Finset.Icc a b).image Nat.cast

theorem zmodInterval_def (p a b : ℕ) :
    zmodInterval p a b = (Finset.Icc a b).image Nat.cast := by rfl

@[simp, grind =]
theorem mem_zmodInterval_iff {p a b : ℕ} {x : ZMod p} :
    x ∈ zmodInterval p a b ↔ ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ (m : ZMod p) = x := by
  simp [zmodInterval, and_assoc]

/-- Natural casts of integers `m` with `a ≤ m ≤ b` belong to `zmodInterval p a b`. -/
theorem natCast_mem_zmodInterval {p a b m : ℕ} (ha : a ≤ m) (hb : m ≤ b) :
    (m : ZMod p) ∈ zmodInterval p a b := mem_zmodInterval_iff.mpr ⟨m, ha, hb, rfl⟩

/-- When `b < p`, membership in `zmodInterval p a b` is equivalent to `a ≤ x.val ∧ x.val ≤ b`. -/
theorem mem_zmodInterval_iff_val {p a b : ℕ} [NeZero p] (hbp : b < p) {x : ZMod p} :
    x ∈ zmodInterval p a b ↔ a ≤ x.val ∧ x.val ≤ b := by
  rw [mem_zmodInterval_iff]
  refine ⟨?_, fun ⟨hax, hxb⟩ ↦ ⟨x.val, hax, hxb, ZMod.natCast_zmod_val x⟩⟩
  rintro ⟨m, ham, hmb, rfl⟩
  have hval := ZMod.val_natCast_of_lt (lt_of_le_of_lt hmb hbp); omega

/-- When `a ≤ b < p`, the modular interval `zmodInterval p a b` has `b + 1 - a` elements. -/
theorem card_zmodInterval {p a b : ℕ} (hab : a ≤ b) (hbp : b < p) :
    (zmodInterval p a b).card = b + 1 - a := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc a b) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    have hv₁ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hm₁.2 hbp)
    have hv₂ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hm₂.2 hbp)
    have hv := congr_arg ZMod.val heq; omega
  calc
    (zmodInterval p a b).card = (Finset.Icc a b).card := Finset.card_image_of_injOn hinj
    _ = b - a + 1 := by rw [Nat.card_Icc]; omega
    _ = b + 1 - a := (Nat.sub_add_comm hab).symm

/-- The `j`-layer of `S ⊆ (Fin 3 → ZMod p)`, projecting `{x ∈ S | x 0 = j}` to `(x 1, x 2)`. -/
def layer3D {p : ℕ} (S : Finset (Fin 3 → ZMod p)) (j : ZMod p) : Finset (Fin 2 → ZMod p) :=
  (S.filter (fun x ↦ x 0 = j)).image (fun x ↦ ![x 1, x 2])

theorem layer3D_def {p : ℕ} (S : Finset (Fin 3 → ZMod p)) (j : ZMod p) :
    layer3D S j = (S.filter (fun x ↦ x 0 = j)).image (fun x ↦ ![x 1, x 2]) := by rfl

@[simp, grind =]
theorem mem_layer3D_iff {p : ℕ} {S : Finset (Fin 3 → ZMod p)} {j : ZMod p}
    {y : Fin 2 → ZMod p} :
    y ∈ layer3D S j ↔ ![j, y 0, y 1] ∈ S := by
  simp only [layer3D, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun hmem ↦ ⟨![j, y 0, y 1], ⟨hmem, rfl⟩, by ext i; fin_cases i <;> rfl⟩⟩
  rintro ⟨x, ⟨hxS, rfl⟩, rfl⟩
  have hx : ![x 0, ![x 1, x 2] 0, ![x 1, x 2] 1] = x := by ext i; fin_cases i <;> rfl
  rwa [hx]

/-- The size of `layer3D S j` equals the number of points in `S` with first coordinate `j`. -/
theorem card_layer3D_eq_card_filter {p : ℕ} (S : Finset (Fin 3 → ZMod p)) (j : ZMod p) :
    (layer3D S j).card = (S.filter (fun x ↦ x 0 = j)).card := by
  rw [layer3D, Finset.card_image_of_injOn]; intro x₁ hx₁ x₂ hx₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
  ext i; fin_cases i
  · exact hx₁.2.trans hx₂.2.symm
  · exact congr_fun heq 0
  · exact congr_fun heq 1

/-- Partitioning `S ⊆ (Fin 3 → ZMod p)` into its `j`-layers sums to `S.card`. -/
theorem card_eq_sum_card_layer3D {p : ℕ} [NeZero p] (S : Finset (Fin 3 → ZMod p)) :
    S.card = ∑ j : ZMod p, (layer3D S j).card := by
  simp_rw [card_layer3D_eq_card_filter]
  exact Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 3 → ZMod p ↦ x 0) (s := S)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))

/-- Every `j`-layer of a `k`-AP-free set in `(Fin 3 → ZMod p)` is `k`-AP-free. -/
theorem isAPFree_layer3D {p k : ℕ} {S : Finset (Fin 3 → ZMod p)}
    (hS : IsAPFree k (S : Set (Fin 3 → ZMod p))) (j : ZMod p) :
    IsAPFree k (layer3D S j : Set (Fin 2 → ZMod p)) := by
  intro a b hb hap
  let a' : Fin 3 → ZMod p := ![j, a 0, a 1]
  let b' : Fin 3 → ZMod p := ![0, b 0, b 1]
  have hb' : b' ≠ 0 := fun h0 ↦ hb <| funext fun r ↦ by
    fin_cases r <;> [exact congr_fun h0 1; exact congr_fun h0 2]
  have hstep : ∀ i : Fin k, a' + (i : ℕ) • b' =
      ![j, (a + (i : ℕ) • b) 0, (a + (i : ℕ) • b) 1] :=
    fun i ↦ by ext r; fin_cases r <;> simp [a', b']
  apply hS a' b' hb'
  intro i
  have hi := mem_layer3D_iff.mp (Finset.mem_coe.mp (hap i))
  rw [Finset.mem_coe, hstep i]
  exact hi

/-- Aleksanyan–Papikian upper bound via the pencil of lines through a point of `S`. -/
theorem maxAPFreeCard_le_sub_linePencil {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    maxAPFreeCard p n (ZMod p) ≤ p ^ n - (p ^ n - 1) / (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_pow : 1 < p ^ n := Nat.one_lt_pow (by omega) hp2
  rw [maxAPFreeCard_le_iff]; intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · let B : Finset (Fin n → ZMod p) := Finset.univ.erase 0
    let U : Finset (ZMod p) := Finset.univ.erase 0
    let Φ : (Fin n → ZMod p) × ZMod p → Fin n → ZMod p := fun yc ↦ yc.2⁻¹ • (yc.1 - x₀)
    have hsub : B ⊆ (Sᶜ ×ˢ U).image Φ := fun b hb ↦ by
      have hex : ∃ i : Fin p, x₀ + (i : ℕ) • b ∉ S := by
        by_contra! hall
        exact hS x₀ b (Finset.mem_erase.mp hb).1 hall
      obtain ⟨i, hi⟩ := hex
      let c : ZMod p := (i.val : ZMod p)
      have hc0 : c ≠ 0 := fun hc ↦ by
        apply hi
        simpa [c, ← Nat.cast_smul_eq_nsmul (ZMod p), hc] using hx₀
      have hpt : x₀ + c • b = x₀ + (i : ℕ) • b := by
        simp [c, Nat.cast_smul_eq_nsmul]
      exact Finset.mem_image.mpr ⟨(x₀ + c • b, c),
        Finset.mem_product.mpr ⟨Finset.mem_compl.mpr (hpt ▸ hi),
          Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩⟩,
        by simp [Φ, add_sub_cancel_left, inv_smul_smul₀ hc0]⟩
    have hmul : p ^ n - 1 ≤ (p - 1) * Sᶜ.card := by
      have hB : B.card = p ^ n - 1 := by simp [B, Finset.card_erase_of_mem]
      have hU : U.card = p - 1 := by simp [U, Finset.card_erase_of_mem]
      calc
        p ^ n - 1 = B.card := hB.symm
        _ ≤ ((Sᶜ ×ˢ U).image Φ).card := Finset.card_le_card hsub
        _ ≤ (Sᶜ ×ˢ U).card := Finset.card_image_le
        _ = (p - 1) * Sᶜ.card := by rw [Finset.card_product, hU, mul_comm]
    have hdiv := Nat.div_le_of_le_mul hmul
    have htot : S.card + Sᶜ.card = p ^ n := by simp
    omega

/-- Cartesian product supermultiplicativity for `maxAPFreeCard` when `1 ≤ k`. -/
theorem maxAPFreeCard_mul_le_add {p k n₁ n₂ : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    maxAPFreeCard k n₁ (ZMod p) * maxAPFreeCard k n₂ (ZMod p) ≤
      maxAPFreeCard k (n₁ + n₂) (ZMod p) := by
  obtain ⟨S₁, hS₁, hcard₁⟩ := maxAPFreeCard_spec hk n₁ (ZMod p)
  obtain ⟨S₂, hS₂, hcard₂⟩ := maxAPFreeCard_spec hk n₂ (ZMod p)
  let emb : (Fin n₁ → ZMod p) × (Fin n₂ → ZMod p) → (Fin (n₁ + n₂) → ZMod p) :=
    fun q ↦ Fin.addCases q.1 q.2
  have hemb_inj : Function.Injective emb := fun q₁ q₂ heq ↦ by
    ext i
    · simpa [emb] using congr_fun heq (Fin.castAdd n₂ i)
    · simpa [emb] using congr_fun heq (Fin.natAdd n₁ i)
  let T : Finset (Fin (n₁ + n₂) → ZMod p) := (S₁ ×ˢ S₂).image emb
  have hT_card : T.card = maxAPFreeCard k n₁ (ZMod p) * maxAPFreeCard k n₂ (ZMod p) := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_product, hcard₁, hcard₂]
  have hT_free : IsAPFree k (T : Set (Fin (n₁ + n₂) → ZMod p)) := by
    intro a b hb hap
    let a₁ : Fin n₁ → ZMod p := fun i ↦ a (Fin.castAdd n₂ i)
    let b₁ : Fin n₁ → ZMod p := fun i ↦ b (Fin.castAdd n₂ i)
    let a₂ : Fin n₂ → ZMod p := fun i ↦ a (Fin.natAdd n₁ i)
    let b₂ : Fin n₂ → ZMod p := fun i ↦ b (Fin.natAdd n₁ i)
    have hb_or : b₁ ≠ 0 ∨ b₂ ≠ 0 := by
      by_contra! hboth; apply hb; ext j
      exact Fin.addCases (fun i ↦ congr_fun hboth.1 i) (fun i ↦ congr_fun hboth.2 i) j
    rcases hb_or with hb₁ | hb₂
    · apply hS₁ a₁ b₁ hb₁
      intro i
      obtain ⟨⟨x₁, x₂⟩, hprod, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hap i))
      have hx₁ : x₁ = a₁ + (i : ℕ) • b₁ :=
        funext fun r ↦ by simpa [emb, a₁, b₁] using congr_fun heq (Fin.castAdd n₂ r)
      exact hx₁ ▸ (Finset.mem_product.mp hprod).1
    · apply hS₂ a₂ b₂ hb₂
      intro i
      obtain ⟨⟨x₁, x₂⟩, hprod, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hap i))
      have hx₂ : x₂ = a₂ + (i : ℕ) • b₂ :=
        funext fun r ↦ by simpa [emb, a₂, b₂] using congr_fun heq (Fin.natAdd n₁ r)
      exact hx₂ ▸ (Finset.mem_product.mp hprod).2
  exact hT_card ▸ hT_free.card_le_maxAPFreeCard

/-- The asymptotic growth base $\alpha_p = \lim_{n \to \infty} r_p(\mathbb{F}_p^n)^{1/n}$. -/
noncomputable def asympBase (p : ℕ) [Fact p.Prime] : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ (maxAPFreeCard p n (ZMod p) : ℝ) ^ (1 / (n : ℝ)))

theorem asympBase_def (p : ℕ) [Fact p.Prime] :
    asympBase p =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ (maxAPFreeCard p n (ZMod p) : ℝ) ^ (1 / (n : ℝ))) := by
  rfl

private lemma maxAPFreeCard_pos_real {p : ℕ} [Fact p.Prime] (n : ℕ) :
    0 < (maxAPFreeCard p n (ZMod p) : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle := (Nat.one_le_pow n (p - 1) (by omega)).trans (pow_pred_le_maxAPFreeCard p n)
  exact_mod_cast hle

private lemma subadditive_neg_log_maxAPFreeCard {p : ℕ} [Fact p.Prime] :
    Subadditive (fun n : ℕ ↦ -Real.log (maxAPFreeCard p n (ZMod p) : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  intro m n
  have hpos_m := maxAPFreeCard_pos_real (p := p) m
  have hpos_n := maxAPFreeCard_pos_real (p := p) n
  have hmul : (maxAPFreeCard p m (ZMod p) : ℝ) * (maxAPFreeCard p n (ZMod p) : ℝ) ≤
      (maxAPFreeCard p (m + n) (ZMod p) : ℝ) := by
    exact_mod_cast maxAPFreeCard_mul_le_add (p := p) (k := p) (n₁ := m) (n₂ := n) (by omega)
  have hlog := Real.log_le_log (mul_pos hpos_m hpos_n) hmul
  rw [Real.log_mul hpos_m.ne' hpos_n.ne'] at hlog; linarith

private lemma bddBelow_neg_log_div_maxAPFreeCard {p : ℕ} [Fact p.Prime] :
    BddBelow (Set.range fun n : ℕ ↦ -Real.log (maxAPFreeCard p n (ZMod p) : ℝ) / (n : ℝ)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine ⟨-Real.log (p : ℝ), ?_⟩; rintro _ ⟨n, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, div_zero]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (by omega : 1 ≤ p))]
  · have hle : (maxAPFreeCard p n (ZMod p) : ℝ) ≤ (p : ℝ) ^ n := by
      exact_mod_cast maxAPFreeCard_le_pow (p := p) (n := n) (k := p)
    have hlog : Real.log (maxAPFreeCard p n (ZMod p) : ℝ) ≤ (n : ℝ) * Real.log (p : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (maxAPFreeCard_pos_real n) hle
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]; linarith

private lemma rpow_maxAPFreeCard_eq_exp {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (maxAPFreeCard p n (ZMod p) : ℝ) ^ (1 / (n : ℝ)) =
      Real.exp (-(-Real.log (maxAPFreeCard p n (ZMod p) : ℝ) / (n : ℝ))) := by
  rw [Real.rpow_def_of_pos (maxAPFreeCard_pos_real n)]; congr 1; ring

private lemma tendsto_rpow_maxAPFreeCard_exp {p : ℕ} [Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ ↦ (maxAPFreeCard p n (ZMod p) : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (Real.exp (-(subadditive_neg_log_maxAPFreeCard (p := p)).lim))) := by
  have hu := subadditive_neg_log_maxAPFreeCard (p := p)
  have htend_exp : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-(-Real.log (maxAPFreeCard p n (ZMod p) : ℝ) / (n : ℝ))))
      Filter.atTop (nhds (Real.exp (-hu.lim))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto hu.lim).comp
      (hu.tendsto_lim (bddBelow_neg_log_div_maxAPFreeCard (p := p)))
  simpa only [← rpow_maxAPFreeCard_eq_exp] using htend_exp

/-- Fekete's lemma guarantees convergence of $r_p(\mathbb{F}_p^n)^{1/n}$ to `asympBase p`. -/
theorem tendsto_rpow_maxAPFreeCard {p : ℕ} [Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ ↦ (maxAPFreeCard p n (ZMod p) : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (asympBase p)) := by
  have htend := tendsto_rpow_maxAPFreeCard_exp (p := p)
  have hlim : asympBase p = Real.exp (-(subadditive_neg_log_maxAPFreeCard (p := p)).lim) :=
    htend.limUnder_eq
  rwa [hlim]

/-- Every finite-dimensional $r_p(\mathbb{F}_p^m)^{1/m}$ (`m ≥ 1`) bounds `asympBase p` below. -/
theorem rpow_maxAPFreeCard_le_asympBase {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (maxAPFreeCard p m (ZMod p) : ℝ) ^ (1 / (m : ℝ)) ≤ asympBase p := by
  have htend := tendsto_rpow_maxAPFreeCard_exp (p := p)
  have hlim : asympBase p = Real.exp (-(subadditive_neg_log_maxAPFreeCard (p := p)).lim) :=
    htend.limUnder_eq
  have hle_div := (subadditive_neg_log_maxAPFreeCard (p := p)).lim_le_div
    (bddBelow_neg_log_div_maxAPFreeCard (p := p)) (by omega : m ≠ 0)
  rw [hlim, rpow_maxAPFreeCard_eq_exp]
  exact Real.exp_le_exp.mpr (neg_le_neg hle_div)

/-- Every `p`-progression-free set `S` in dimension `m ≥ 1` gives `|S|^{1/m} ≤ asympBase p`. -/
theorem rpow_card_le_asympBase_of_isAPFree {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {S : Finset (Fin m → ZMod p)} (hS : IsAPFree p (S : Set (Fin m → ZMod p))) :
    (S.card : ℝ) ^ (1 / (m : ℝ)) ≤ asympBase p := by
  have hle : (S.card : ℝ) ≤ (maxAPFreeCard p m (ZMod p) : ℝ) := by
    exact_mod_cast hS.card_le_maxAPFreeCard
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)).trans
    (rpow_maxAPFreeCard_le_asympBase hm)

end Papers.arxiv_2310_03382

end
