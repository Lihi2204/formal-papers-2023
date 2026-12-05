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

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2310_03382.Defs
import PaperLib.Combinatorics.Design.AffineBlocking.PlaneBound
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Recursive Hyperplane Upper Bounds and Three-Dimensional Corollaries

Affine-hyperplane pair-incidence double counting, the recursive quadratic upper bound on
$r_k(\mathbb{F}_p^{n+1})$ in terms of $r_k(\mathbb{F}_p^n)$ over canonical
`AffineBlocking.maxAPFreeCard`, and the resulting explicit three-dimensional upper bounds on
$r_p(\mathbb{F}_p^3)$ for `arXiv:2310.03382` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03382

open PaperLib.AffineBlocking

/-! ### Normalized Projective Directions and Submodule Counting -/

/-- A vector `v : Fin m → ZMod p` is normalized if its first nonzero coordinate equals `1`. -/
private def IsNormDir {p m : ℕ} (v : Fin m → ZMod p) : Prop :=
  ∃ i : Fin m, v i = 1 ∧ ∀ j : Fin m, j < i → v j = 0

private lemma IsNormDir.ne_zero {p m : ℕ} [Fact p.Prime] {v : Fin m → ZMod p}
    (hv : IsNormDir v) : v ≠ 0 := by
  obtain ⟨i, hi1, -⟩ := hv
  exact fun h0 ↦ one_ne_zero (hi1.symm.trans (congr_fun h0 i))

private lemma exists_isNormDir_smul {p m : ℕ} [Fact p.Prime] {w : Fin m → ZMod p}
    (hw : w ≠ 0) : ∃ (u : ZMod p) (v : Fin m → ZMod p), u ≠ 0 ∧ IsNormDir v ∧ u • v = w := by
  classical
  let nz : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ w i ≠ 0
  have hne : nz.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hw (funext fun i ↦ ?_); by_contra hwi
    exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwi⟩)
  let i₀ : Fin m := nz.min' hne
  have hi₀_ne : w i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hne)).2
  refine ⟨w i₀, (w i₀)⁻¹ • w, hi₀_ne, ⟨i₀, by simp [inv_mul_cancel₀ hi₀_ne], fun j hj ↦ ?_⟩,
    smul_inv_smul₀ hi₀_ne w⟩
  have hj_zero : w j = 0 := by
    by_contra hj_ne
    exact not_lt_of_ge (Finset.min'_le nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)) hj
  simp [hj_zero]

private lemma isNormDir_smul_inj {p m : ℕ} [Fact p.Prime] {u₁ u₂ : ZMod p}
    {v₁ v₂ : Fin m → ZMod p} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hv₁ : IsNormDir v₁) (hv₂ : IsNormDir v₂) (heq : u₁ • v₁ = u₂ • v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨i₁, hi₁, hlt₁⟩ := hv₁
  obtain ⟨i₂, hi₂, hlt₂⟩ := hv₂
  have hii : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hval := congr_fun heq i₁
      simp only [Pi.smul_apply, smul_eq_mul, hi₁, hlt₂ i₁ hlt, mul_one, mul_zero] at hval
      exact (hu₁ hval).elim
    · rfl
    · have hval := congr_fun heq i₂
      simp only [Pi.smul_apply, smul_eq_mul, hi₂, hlt₁ i₂ hgt, mul_one, mul_zero] at hval
      exact (hu₂ hval.symm).elim
  subst hii
  have hu : u₁ = u₂ := by simpa [hi₁, hi₂] using congr_fun heq i₁
  subst hu
  exact ⟨rfl, by simpa [inv_smul_smul₀ hu₁] using congr_arg (u₁⁻¹ • ·) heq⟩

private lemma card_filter_isNormDir_mem_submodule_mul {p m : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin m → ZMod p)) [DecidablePred (· ∈ W)]
    [DecidablePred (IsNormDir (p := p) (m := m))] :
    (Finset.univ.filter fun v : Fin m → ZMod p ↦ IsNormDir v ∧ v ∈ W).card * (p - 1) =
      p ^ Module.finrank (ZMod p) W - 1 := by
  let N := Finset.univ.filter fun v : Fin m → ZMod p ↦ IsNormDir v ∧ v ∈ W
  let U : Finset (ZMod p) := Finset.univ.erase 0
  let Wne : Finset (Fin m → ZMod p) := (Finset.univ.filter (· ∈ W)).erase 0
  have hbij : (N ×ˢ U).card = Wne.card := by
    refine Finset.card_bij (fun vu _ ↦ vu.2 • vu.1) ?_ ?_ ?_
    · intro ⟨v, u⟩ hvu
      obtain ⟨hvN, huU⟩ := Finset.mem_product.mp hvu
      obtain ⟨-, hvv, hvW⟩ := Finset.mem_filter.mp hvN
      exact Finset.mem_erase.mpr ⟨smul_ne_zero (Finset.mem_erase.mp huU).1 hvv.ne_zero,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.smul_mem u hvW⟩⟩
    · intro ⟨v₁, u₁⟩ h₁ ⟨v₂, u₂⟩ h₂ heq
      obtain ⟨hv₁, hu₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hv₂, hu₂⟩ := Finset.mem_product.mp h₂
      obtain ⟨rfl, rfl⟩ := isNormDir_smul_inj (Finset.mem_erase.mp hu₁).1
        (Finset.mem_erase.mp hu₂).1 (Finset.mem_filter.mp hv₁).2.1
        (Finset.mem_filter.mp hv₂).2.1 heq
      rfl
    · intro w hw
      obtain ⟨hw0, hw_filt⟩ := Finset.mem_erase.mp hw
      obtain ⟨u, v, hu0, hv, huv⟩ := exists_isNormDir_smul hw0
      have hvW : v ∈ W := by
        have hsmul : u⁻¹ • w ∈ W := W.smul_mem u⁻¹ (Finset.mem_filter.mp hw_filt).2
        rwa [← huv, inv_smul_smul₀ hu0] at hsmul
      exact ⟨(v, u), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hvW⟩,
          Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u⟩⟩, huv⟩
  have hU : U.card = p - 1 := by simp [U, Finset.card_erase_of_mem]
  have hWcard : (Finset.univ.filter (· ∈ W)).card = p ^ Module.finrank (ZMod p) W := by
    rw [← Set.ncard_coe_finset]
    have hcoe : ((Finset.univ.filter (· ∈ W) : Finset (Fin m → ZMod p)) :
        Set (Fin m → ZMod p)) = (W : Set (Fin m → ZMod p)) := by ext; simp
    rw [hcoe, ← Nat.card_coe_set_eq]
    exact (Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)).trans (by rw [Nat.card_zmod])
  have h0W : (0 : Fin m → ZMod p) ∈ Finset.univ.filter (· ∈ W) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩
  rwa [Finset.card_product, hU, Finset.card_erase_of_mem h0W, hWcard] at hbij

private lemma card_filter_isNormDir {p m : ℕ} [Fact p.Prime]
    [DecidablePred (IsNormDir (p := p) (m := m))] :
    (Finset.univ.filter (IsNormDir (p := p) (m := m))).card = (p ^ m - 1) / (p - 1) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have htop := card_filter_isNormDir_mem_submodule_mul
    (⊤ : Submodule (ZMod p) (Fin m → ZMod p))
  have hfilt : (Finset.univ.filter fun v : Fin m → ZMod p ↦ IsNormDir v ∧
      v ∈ (⊤ : Submodule (ZMod p) (Fin m → ZMod p))) =
      Finset.univ.filter (IsNormDir (p := p) (m := m)) := by ext; simp
  rw [hfilt, finrank_top, Module.finrank_pi, Fintype.card_fin] at htop
  rw [← htop, Nat.mul_div_cancel _ (by omega)]

private lemma card_filter_isNormDir_dot_eq_zero {p n : ℕ} [Fact p.Prime]
    {d : Fin (n + 1) → ZMod p} (hd : d ≠ 0)
    [DecidablePred (IsNormDir (p := p) (m := n + 1))] :
    (Finset.univ.filter fun v : Fin (n + 1) → ZMod p ↦
        IsNormDir v ∧ ∑ i, v i * d i = 0).card = (p ^ n - 1) / (p - 1) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let W := (affineHyperplane d 0).direction
  have hdim_add : Module.finrank (ZMod p) W + 1 = Fintype.card (Fin (n + 1)) := by
    have hcodim := isCodimAffineSubspace_one_affineHyperplane hd 0
    rw [isCodimAffineSubspace_fin_iff] at hcodim
    rw [Fintype.card_fin]
    exact hcodim.2
  rw [Fintype.card_fin] at hdim_add
  have hfilt : (Finset.univ.filter fun v : Fin (n + 1) → ZMod p ↦
      IsNormDir v ∧ ∑ i, v i * d i = 0) =
      Finset.univ.filter fun v ↦ IsNormDir v ∧ v ∈ W := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, W,
      mem_direction_affineHyperplane_iff hd]
    exact and_congr_right' (by simp_rw [mul_comm])
  rw [hfilt, ← Nat.mul_div_cancel
    (Finset.univ.filter fun v ↦ IsNormDir v ∧ v ∈ W).card (by omega : 0 < p - 1),
    card_filter_isNormDir_mem_submodule_mul W, show Module.finrank (ZMod p) W = n by omega]

private lemma affineHyperplane_smul {p m : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (v : Fin m → ZMod p) (c : ZMod p) :
    affineHyperplane (u • v) c = affineHyperplane v (u⁻¹ * c) := by
  ext x
  simp only [mem_affineHyperplane_iff, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  exact ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ hu],
    fun h ↦ by rw [h, mul_inv_cancel_left₀ hu]⟩

private lemma exists_isNormDir_affineHyperplane_eq {p n : ℕ} [Fact p.Prime]
    {H : AffineSubspace (ZMod p) (Fin (n + 1) → ZMod p)}
    (hH : (H : Set (Fin (n + 1) → ZMod p)).Nonempty)
    (hdim : Module.finrank (ZMod p) H.direction = n) :
    ∃ (v : Fin (n + 1) → ZMod p) (c : ZMod p),
      IsNormDir v ∧ H = affineHyperplane v c := by
  have hcodim : IsCodimAffineSubspace (ZMod p) 1 H :=
    isCodimAffineSubspace_fin_iff.mpr ⟨hH, by omega⟩
  obtain ⟨a, ha, c₀, rfl⟩ :=
    isCodimAffineSubspace_one_iff_exists_affineHyperplane.mp hcodim
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_isNormDir_smul ha
  exact ⟨v, u⁻¹ * c₀, hv, affineHyperplane_smul hu v c₀⟩

private lemma affineHyperplane_inj_of_isNormDir {p m : ℕ} [Fact p.Prime]
    {v₁ v₂ : Fin m → ZMod p} {c₁ c₂ : ZMod p} (hv₁ : IsNormDir v₁) (hv₂ : IsNormDir v₂)
    (heq : affineHyperplane v₁ c₁ = affineHyperplane v₂ c₂) :
    v₁ = v₂ ∧ c₁ = c₂ := by
  obtain ⟨μ, hμ, hv_eq, hc_eq⟩ :=
    (affineHyperplane_eq_iff hv₁.ne_zero hv₂.ne_zero c₁ c₂).mp heq
  have hsmul : μ • v₁ = (1 : ZMod p) • v₂ := by rw [← hv_eq, one_smul]
  obtain ⟨hmu1, hv12⟩ := isNormDir_smul_inj hμ one_ne_zero hv₁ hv₂ hsmul
  exact ⟨hv12, by rw [hc_eq, hmu1, one_mul]⟩

/-! ### Affine Hyperplane Pair-Incidence Double Counting -/

/-- Number of pairs `(P, H)` where `P` is a `2`-element subset of `A` contained in a nonempty
`n`-dimensional affine hyperplane `H` of `Fin (n + 1) → ZMod p`. -/
noncomputable def hyperplanePairCount {p n : ℕ} (A : Finset (Fin (n + 1) → ZMod p)) : ℕ :=
  Set.ncard {q : Finset (Fin (n + 1) → ZMod p) ×
      AffineSubspace (ZMod p) (Fin (n + 1) → ZMod p) |
    q.1 ∈ A.powersetCard 2 ∧ (q.2 : Set (Fin (n + 1) → ZMod p)).Nonempty ∧
    Module.finrank (ZMod p) q.2.direction = n ∧
    (q.1 : Set (Fin (n + 1) → ZMod p)) ⊆ (q.2 : Set (Fin (n + 1) → ZMod p))}

/-- Definitional unfolding of `hyperplanePairCount`. -/
theorem hyperplanePairCount_def {p n : ℕ} (A : Finset (Fin (n + 1) → ZMod p)) :
    hyperplanePairCount A =
      Set.ncard {q : Finset (Fin (n + 1) → ZMod p) ×
          AffineSubspace (ZMod p) (Fin (n + 1) → ZMod p) |
        q.1 ∈ A.powersetCard 2 ∧ (q.2 : Set (Fin (n + 1) → ZMod p)).Nonempty ∧
        Module.finrank (ZMod p) q.2.direction = n ∧
        (q.1 : Set (Fin (n + 1) → ZMod p)) ⊆ (q.2 : Set (Fin (n + 1) → ZMod p))} := by
  rfl

private lemma hyperplanePairCount_eq_card_filter_product {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin (n + 1) → ZMod p)) [DecidablePred (IsNormDir (p := p) (m := n + 1))] :
    hyperplanePairCount A =
      (((A.powersetCard 2) ×ˢ ((Finset.univ.filter (IsNormDir (p := p) (m := n + 1))) ×ˢ
          (Finset.univ : Finset (ZMod p)))).filter
        fun q ↦ ∀ x ∈ q.1, ∑ i, q.2.1 i * x i = q.2.2).card := by
  classical
  let F := (((A.powersetCard 2) ×ˢ ((Finset.univ.filter (IsNormDir (p := p) (m := n + 1))) ×ˢ
      (Finset.univ : Finset (ZMod p)))).filter fun q ↦ ∀ x ∈ q.1, ∑ i, q.2.1 i * x i = q.2.2)
  let Φ : Finset (Fin (n + 1) → ZMod p) × ((Fin (n + 1) → ZMod p) × ZMod p) →
      Finset (Fin (n + 1) → ZMod p) × AffineSubspace (ZMod p) (Fin (n + 1) → ZMod p) :=
    fun q ↦ (q.1, affineHyperplane q.2.1 q.2.2)
  have himg : ((F.image Φ : Finset _) : Set (Finset (Fin (n + 1) → ZMod p) ×
        AffineSubspace (ZMod p) (Fin (n + 1) → ZMod p))) = {q |
      q.1 ∈ A.powersetCard 2 ∧ (q.2 : Set (Fin (n + 1) → ZMod p)).Nonempty ∧
      Module.finrank (ZMod p) q.2.direction = n ∧
      (q.1 : Set (Fin (n + 1) → ZMod p)) ⊆ (q.2 : Set (Fin (n + 1) → ZMod p))} := by
    rw [Finset.coe_image]; ext ⟨P, H⟩; constructor
    · rintro ⟨⟨P', ⟨v, c⟩⟩, hmem, hΦ⟩
      simp only [Φ, Prod.mk.injEq] at hΦ; obtain ⟨rfl, rfl⟩ := hΦ
      obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hP, hvc⟩ := Finset.mem_product.mp hprod
      have hv : IsNormDir v := (Finset.mem_filter.mp (Finset.mem_product.mp hvc).1).2
      have hcodim := isCodimAffineSubspace_one_affineHyperplane hv.ne_zero c
      have hdim := hcodim.finrank_direction
      rw [Module.finrank_fin_fun] at hdim
      simp only [Set.mem_ofPred_eq]
      refine ⟨hP, hcodim.nonempty, by omega,
        fun x hx ↦ (mem_affineHyperplane_iff v c x).mpr (hsub x hx)⟩
    · rintro ⟨hP, hH, hdim, hsub⟩
      obtain ⟨v, c, hv, rfl⟩ := exists_isNormDir_affineHyperplane_eq hH hdim
      exact ⟨(P, (v, c)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩,
          Finset.mem_univ c⟩⟩,
        fun x hx ↦ (mem_affineHyperplane_iff v c x).mp (hsub hx)⟩, rfl⟩
  have hinj : Set.InjOn Φ (F : Set _) := by
    rintro ⟨P₁, v₁, c₁⟩ h₁ ⟨P₂, v₂, c₂⟩ h₂ heq
    simp only [Φ, Prod.mk.injEq] at heq; obtain ⟨rfl, hH⟩ := heq
    have hv₁ : IsNormDir v₁ := (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).2).1).2
    have hv₂ : IsNormDir v₂ := (Finset.mem_filter.mp (Finset.mem_product.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).2).1).2
    obtain ⟨rfl, rfl⟩ := affineHyperplane_inj_of_isNormDir hv₁ hv₂ hH; rfl
  rw [hyperplanePairCount_def, ← himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

private lemma card_filter_product {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((S ×ˢ T).filter P).card = ∑ s ∈ S, (T.filter fun t ↦ P (s, t)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private lemma card_filter_product_swap {α β : Type*} (S : Finset α) (T : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((S ×ˢ T).filter P).card = ∑ t ∈ T, (S.filter fun s ↦ P (s, t)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]

/-- Every `2`-element subset of `A ⊆ Fin (n + 1) → ZMod p` lies in `(p ^ n - 1) / (p - 1)`
`n`-dimensional affine hyperplanes, so `hyperplanePairCount A` equals
`((p ^ n - 1) / (p - 1)) * A.card.choose 2`. -/
theorem hyperplanePairCount_eq {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin (n + 1) → ZMod p)) :
    hyperplanePairCount A = ((p ^ n - 1) / (p - 1)) * A.card.choose 2 := by
  classical
  rw [hyperplanePairCount_eq_card_filter_product, card_filter_product]
  let N := Finset.univ.filter (IsNormDir (p := p) (m := n + 1))
  have hfiber : ∀ P ∈ A.powersetCard 2,
      ((N ×ˢ (Finset.univ : Finset (ZMod p))).filter
          fun vc ↦ ∀ x ∈ P, ∑ i, vc.1 i * x i = vc.2).card =
        (p ^ n - 1) / (p - 1) := by
    intro P hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    rw [card_filter_product]
    have hinner : ∀ v ∈ N,
        ((Finset.univ : Finset (ZMod p)).filter fun c ↦
          ∀ x ∈ ({a, b} : Finset (Fin (n + 1) → ZMod p)), ∑ i, v i * x i = c).card =
          if ∑ i, v i * (b - a) i = 0 then 1 else 0 := fun v _ ↦ by
      have hdiff : (∑ i, v i * (b - a) i = 0) ↔ (∑ i, v i * a i = ∑ i, v i * b i) := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]; exact eq_comm
      split_ifs with h0
      · rw [show ((Finset.univ : Finset (ZMod p)).filter fun c ↦
            ∀ x ∈ ({a, b} : Finset (Fin (n + 1) → ZMod p)), ∑ i, v i * x i = c) =
            {∑ i, v i * a i} by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq, hdiff.mp h0]
          exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h.symm⟩⟩, Finset.card_singleton]
      · rw [show ((Finset.univ : Finset (ZMod p)).filter fun c ↦
            ∀ x ∈ ({a, b} : Finset (Fin (n + 1) → ZMod p)), ∑ i, v i * x i = c) = ∅ by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl hba; exact h0 (hdiff.mpr hba.symm), Finset.card_empty]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.card_eq_sum_ones,
      show (N.filter fun v ↦ ∑ i, v i * (b - a) i = 0) =
        Finset.univ.filter fun v ↦ IsNormDir v ∧ ∑ i, v i * (b - a) i = 0 by ext v; simp [N]]
    exact card_filter_isNormDir_dot_eq_zero (sub_ne_zero.mpr hab.symm)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
    mul_comm]

private lemma hyperplanePairCount_eq_sum_dotHyperplane {p n : ℕ} [Fact p.Prime]
    (A : Finset (Fin (n + 1) → ZMod p)) [DecidablePred (IsNormDir (p := p) (m := n + 1))] :
    hyperplanePairCount A =
      ∑ v ∈ Finset.univ.filter (IsNormDir (p := p) (m := n + 1)),
        ∑ c : ZMod p, ((A.filter fun x ↦ ∑ i, v i * x i = c).card).choose 2 := by
  rw [hyperplanePairCount_eq_card_filter_product, card_filter_product_swap, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hpow : ((A.powersetCard 2).filter fun P ↦ ∀ x ∈ P, ∑ i, v i * x i = c) =
      (A.filter fun x ↦ ∑ i, v i * x i = c).powersetCard 2 := by
    ext P; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    exact ⟨fun ⟨⟨hPA, hcard⟩, hc⟩ ↦ ⟨fun x hx ↦ ⟨hPA hx, hc x hx⟩, hcard⟩,
      fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun x hx ↦ (hsub hx).1, hcard⟩, fun x hx ↦ (hsub hx).2⟩⟩
  rw [hpow, Finset.card_powersetCard]

private lemma cast_choose_two (m : ℕ) : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]; ring

private lemma cast_div_pow_sub_one {p : ℕ} (hp2 : 2 ≤ p) (m : ℕ) :
    (((p ^ m - 1) / (p - 1) : ℕ) : ℝ) = ((p : ℝ) ^ m - 1) / ((p : ℝ) - 1) := by
  have hdvd : (p - 1) * (∑ i ∈ Finset.range m, p ^ i) = p ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ', Nat.sub_mul, one_mul]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
      have hle : p ^ m ≤ p * p ^ m := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have hp_ne : (p : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp2]
  rw [eq_div_iff hp_ne, show (p ^ m - 1) / (p - 1) = ∑ i ∈ Finset.range m, p ^ i by
    rw [← hdvd, Nat.mul_div_cancel_left _ (by omega)]]
  have hcast := congr_arg (Nat.cast : ℕ → ℝ) hdvd
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (Nat.one_le_pow m p (by omega))] at hcast
  simpa [mul_comm] using hcast

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) : (∑ i ∈ s, (u i) ^ 2) ≤ (∑ i ∈ s, u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [hu a (Finset.mem_insert_self a t),
      Finset.sum_nonneg fun i hi ↦ hu i (Finset.mem_insert_of_mem hi),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

private lemma sum_mul_sub_one_le_of_le {p : ℕ} [NeZero p] (m : ZMod p → ℝ) (r R : ℝ)
    (hm : ∀ c : ZMod p, m c ≤ r) (hsum : (∑ c : ZMod p, m c) = R) :
    (∑ c : ZMod p, m c * (m c - 1)) ≤
      ((p : ℝ) - 1) * (r * (r - 1)) + (R - ((p : ℝ) - 1) * r) * (R - ((p : ℝ) - 1) * r - 1) := by
  let u : ZMod p → ℝ := fun c ↦ r - m c
  have hu : 0 ≤ (∑ c : ZMod p, u c) ^ 2 - ∑ c : ZMod p, (u c) ^ 2 :=
    sub_nonneg.mpr (sum_sq_le_sq_sum_of_nonneg Finset.univ u fun c _ ↦ sub_nonneg.mpr (hm c))
  have hsum_u : (∑ c : ZMod p, u c) = (p : ℝ) * r - R := by simp [u, Finset.sum_sub_distrib, hsum]
  have hsum_u2 : (∑ c : ZMod p, (u c) ^ 2) =
      (p : ℝ) * r ^ 2 - 2 * r * R + ∑ c : ZMod p, (m c) ^ 2 := by
    simp_rw [show ∀ c : ZMod p, (u c) ^ 2 = r ^ 2 - 2 * r * m c + (m c) ^ 2 from
      fun c ↦ by dsimp [u]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    simp
  have hsum_mm : (∑ c : ZMod p, m c * (m c - 1)) = (∑ c : ZMod p, (m c) ^ 2) - R := by
    simp_rw [show ∀ c : ZMod p, m c * (m c - 1) = (m c) ^ 2 - m c from fun _ ↦ by ring,
      Finset.sum_sub_distrib, hsum]
  rw [hsum_u, hsum_u2] at hu; linarith

/-- Upper bound on the hyperplane pair-incidence count of a `k`-progression-free set
`A ⊆ Fin (n + 1) → ZMod p` obtained by partitioning affine hyperplanes into
`(p ^ (n + 1) - 1) / (p - 1)` parallel classes of `p` hyperplanes. -/
theorem hyperplanePairCount_le {p n k : ℕ} [Fact p.Prime]
    {A : Finset (Fin (n + 1) → ZMod p)} (hA : IsAPFree k (A : Set (Fin (n + 1) → ZMod p))) :
    (hyperplanePairCount A : ℝ) ≤
      (((p : ℝ) ^ (n + 1) - 1) / ((p : ℝ) - 1)) *
        (((p : ℝ) - 1) *
            ((maxAPFreeCard k n (ZMod p) : ℝ) * ((maxAPFreeCard k n (ZMod p) : ℝ) - 1) / 2) +
          ((A.card : ℝ) - ((p : ℝ) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ)) *
            ((A.card : ℝ) - ((p : ℝ) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ) - 1) / 2) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [hyperplanePairCount_eq_sum_dotHyperplane, Nat.cast_sum]
  let r : ℝ := maxAPFreeCard k n (ZMod p)
  let R : ℝ := A.card
  let B : ℝ := ((p : ℝ) - 1) * (r * (r - 1) / 2) +
    (R - ((p : ℝ) - 1) * r) * (R - ((p : ℝ) - 1) * r - 1) / 2
  have hclass : ∀ v ∈ Finset.univ.filter (IsNormDir (p := p) (m := n + 1)),
      ((∑ c : ZMod p, ((A.filter fun x ↦ ∑ i, v i * x i = c).card).choose 2 : ℕ) : ℝ) ≤ B := by
    intro v hv
    have hvn : IsNormDir v := (Finset.mem_filter.mp hv).2
    rw [Nat.cast_sum]; simp_rw [cast_choose_two]
    let m : ZMod p → ℝ := fun c ↦ (A.filter fun x ↦ ∑ i, v i * x i = c).card
    have hm_le : ∀ c : ZMod p, m c ≤ r := fun c ↦ by
      have hcodim := isCodimAffineSubspace_one_affineHyperplane hvn.ne_zero c
      have hdim := hcodim.finrank_direction
      rw [Module.finrank_fin_fun] at hdim
      have hle := card_inter_affineSubspace_le_maxAPFreeCard hA hcodim.nonempty (by omega : _ = n)
      rw [← show (A.filter fun x ↦ ∑ i, v i * x i = c) =
          A.filter (· ∈ affineHyperplane v c) by ext; simp] at hle
      exact Nat.cast_le.mpr hle
    have hm_sum : (∑ c : ZMod p, m c) = R := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin (n + 1) → ZMod p ↦ ∑ i, v i * x i) (s := A) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      dsimp only [m, R]; rw [← Nat.cast_sum]; exact congr_arg Nat.cast hfib.symm
    have hconv := sum_mul_sub_one_le_of_le m r R hm_le hm_sum
    have hmul2 : 2 * (∑ c : ZMod p, m c * (m c - 1) / 2) = ∑ c : ZMod p, m c * (m c - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    change (∑ c : ZMod p, m c * (m c - 1) / 2) ≤ B; dsimp only [B]; linarith
  refine (Finset.sum_le_sum hclass).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_filter_isNormDir, cast_div_pow_sub_one hp2 (n + 1)]

/-! ### Quadratic Inequality, Root Separation, and Recursive Upper Bound -/

/-- Quadratic recurrence inequality satisfied by `maxAPFreeCard k (n + 1) (ZMod p)` in terms of
`maxAPFreeCard k n (ZMod p)` via hyperplane double counting. -/
theorem maxAPFreeCard_succ_quadratic_nonneg {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (p : ℝ) ^ n * (maxAPFreeCard k (n + 1) (ZMod p) : ℝ) ^ 2 -
      ((p : ℝ) ^ n + 2 * ((p : ℝ) ^ (n + 1) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ)) *
        (maxAPFreeCard k (n + 1) (ZMod p) : ℝ) +
      ((p : ℝ) ^ (n + 2) - (p : ℝ)) * (maxAPFreeCard k n (ZMod p) : ℝ) ^ 2 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨A, hA, hAcard⟩ := maxAPFreeCard_spec hk (n + 1) (ZMod p)
  have hub := hyperplanePairCount_le hA
  rw [hyperplanePairCount_eq, Nat.cast_mul, cast_div_pow_sub_one hp2 n, cast_choose_two,
    hAcard] at hub
  let R : ℝ := maxAPFreeCard k (n + 1) (ZMod p)
  let r : ℝ := maxAPFreeCard k n (ZMod p)
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hub (mul_pos (by positivity : (0 : ℝ) < 2) hp_pos).le
  have hident : 2 * ((p : ℝ) - 1) *
        ((((p : ℝ) ^ (n + 1) - 1) / ((p : ℝ) - 1)) *
          (((p : ℝ) - 1) * (r * (r - 1) / 2) +
            (R - ((p : ℝ) - 1) * r) * (R - ((p : ℝ) - 1) * r - 1) / 2)) -
      2 * ((p : ℝ) - 1) * ((((p : ℝ) ^ n - 1) / ((p : ℝ) - 1)) * (R * (R - 1) / 2)) =
      ((p : ℝ) - 1) * ((p : ℝ) ^ n * R ^ 2 -
        ((p : ℝ) ^ n + 2 * ((p : ℝ) ^ (n + 1) - 1) * r) * R +
        ((p : ℝ) ^ (n + 2) - (p : ℝ)) * r ^ 2) := by
    field_simp [hp_pos.ne']; ring
  exact nonneg_of_mul_nonneg_right (by linarith) hp_pos

private lemma maxAPFreeCard_succ_lt_larger_root {p k : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hk3 : 3 ≤ k) (n : ℕ) :
    (maxAPFreeCard k (n + 1) (ZMod p) : ℝ) <
      (2 * ((p : ℝ) ^ (n + 1) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ) + (p : ℝ) ^ n +
        Real.sqrt (4 * ((p : ℝ) ^ (n + 1) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ) *
          ((p : ℝ) ^ n - (maxAPFreeCard k n (ZMod p) : ℝ)) + (p : ℝ) ^ (2 * n))) /
        (2 * (p : ℝ) ^ n) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [maxAPFreeCard_zero (by omega : 2 ≤ k)]
    simp only [Nat.cast_one, pow_zero, zero_add, pow_one, mul_zero, sub_self, mul_one,
      Real.sqrt_one]
    have hlt : (maxAPFreeCard k 1 (ZMod p) : ℝ) < p := by
      exact_mod_cast (show maxAPFreeCard k 1 (ZMod p) < p by
        simpa using maxAPFreeCard_lt_pow (p := p) (n := 1) (k := k) (by omega) le_rfl)
    linarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let r : ℝ := maxAPFreeCard k n (ZMod p)
    have hsing : IsAPFree k (({0} : Finset (Fin n → ZMod p)) : Set (Fin n → ZMod p)) := by
      rw [Finset.coe_singleton]; exact isAPFree_singleton (by omega) 0
    have hr_pos : 0 < r := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (by simpa using hsing.card_le_maxAPFreeCard))
    have hr_lt : r < (p : ℝ) ^ n := by
      dsimp only [r]; exact_mod_cast maxAPFreeCard_lt_pow (by omega) hn1
    have hp_pow1 : 1 < (p : ℝ) ^ (n + 1) :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < p)) (by omega)
    have hterm_pos : 0 < 4 * ((p : ℝ) ^ (n + 1) - 1) * r * ((p : ℝ) ^ n - r) :=
      mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hp_pow1)) hr_pos) (sub_pos.mpr hr_lt)
    have hp2n : (p : ℝ) ^ (2 * n) = ((p : ℝ) ^ n) ^ 2 := by ring
    have hsqrt_gt : (p : ℝ) ^ n <
        Real.sqrt (4 * ((p : ℝ) ^ (n + 1) - 1) * r * ((p : ℝ) ^ n - r) + (p : ℝ) ^ (2 * n)) := by
      conv_lhs => rw [← Real.sqrt_sq (pow_nonneg hp_pos.le n), ← hp2n]
      exact Real.sqrt_lt_sqrt (pow_nonneg hp_pos.le (2 * n)) (by linarith)
    have hR_le : (maxAPFreeCard k (n + 1) (ZMod p) : ℝ) ≤ (p : ℝ) * r := by
      dsimp only [r]; exact_mod_cast maxAPFreeCard_succ_le_mul (p := p) (n := n) (k := k)
    rw [lt_div_iff₀ (by positivity : 0 < 2 * (p : ℝ) ^ n)]
    have hexp : 2 * ((p : ℝ) ^ (n + 1) - 1) * r + (p : ℝ) ^ n + (p : ℝ) ^ n -
        (p : ℝ) * r * (2 * (p : ℝ) ^ n) = 2 * ((p : ℝ) ^ n - r) := by ring
    nlinarith

/-- Recursive hyperplane upper bound on `maxAPFreeCard k (n + 1) (ZMod p)` in terms of
`maxAPFreeCard k n (ZMod p)` for prime `p ≥ 3` and `3 ≤ k ≤ p`. -/
theorem maxAPFreeCard_succ_le {p k : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hk3 : 3 ≤ k) (_hkp : k ≤ p) (n : ℕ) :
    (maxAPFreeCard k (n + 1) (ZMod p) : ℝ) ≤
      (2 * ((p : ℝ) ^ (n + 1) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ) + (p : ℝ) ^ n -
        Real.sqrt (4 * ((p : ℝ) ^ (n + 1) - 1) * (maxAPFreeCard k n (ZMod p) : ℝ) *
          ((p : ℝ) ^ n - (maxAPFreeCard k n (ZMod p) : ℝ)) + (p : ℝ) ^ (2 * n))) /
        (2 * (p : ℝ) ^ n) := by
  let R : ℝ := maxAPFreeCard k (n + 1) (ZMod p)
  let r : ℝ := maxAPFreeCard k n (ZMod p)
  let D : ℝ := 4 * ((p : ℝ) ^ (n + 1) - 1) * r * ((p : ℝ) ^ n - r) + (p : ℝ) ^ (2 * n)
  let B : ℝ := 2 * ((p : ℝ) ^ (n + 1) - 1) * r + (p : ℝ) ^ n
  let rootMinus : ℝ := (B - Real.sqrt D) / (2 * (p : ℝ) ^ n)
  let rootPlus : ℝ := (B + Real.sqrt D) / (2 * (p : ℝ) ^ n)
  have hp_pos : (0 : ℝ) < p := by positivity
  have ha_pos : 0 < (p : ℝ) ^ n := pow_pos hp_pos n
  have hr_le : r ≤ (p : ℝ) ^ n := by
    dsimp only [r]; exact_mod_cast maxAPFreeCard_le_pow (p := p) (n := n) (k := k)
  have hp_pow1 : 1 ≤ (p : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (add_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr hp_pow1)) (Nat.cast_nonneg _))
    (sub_nonneg.mpr hr_le)) (pow_nonneg hp_pos.le (2 * n)))
  have hfactor : (p : ℝ) ^ n * (R - rootMinus) * (R - rootPlus) =
      (p : ℝ) ^ n * R ^ 2 - ((p : ℝ) ^ n + 2 * ((p : ℝ) ^ (n + 1) - 1) * r) * R +
        ((p : ℝ) ^ (n + 2) - (p : ℝ)) * r ^ 2 := by
    dsimp only [rootMinus, rootPlus]; field_simp [ha_pos.ne']
    rw [show ((p : ℝ) ^ n * R * 2 - (B - Real.sqrt D)) *
        ((p : ℝ) ^ n * R * 2 - (B + Real.sqrt D)) =
        ((p : ℝ) ^ n * R * 2 - B) ^ 2 - Real.sqrt D ^ 2 by ring, hsq]
    dsimp only [B, D]; ring
  have hquad : 0 ≤ (p : ℝ) ^ n * (R - rootMinus) * (R - rootPlus) :=
    hfactor ▸ maxAPFreeCard_succ_quadratic_nonneg (by omega) n
  have hlt_plus : R < rootPlus := maxAPFreeCard_succ_lt_larger_root hp hk3 n
  by_contra! hgt
  linarith [mul_neg_of_pos_of_neg (mul_pos ha_pos (sub_pos.mpr hgt)) (sub_neg.mpr hlt_plus)]

/-! ### Explicit Three-Dimensional Upper Bounds -/

/-- Radical upper bound on `maxAPFreeCard p 3 (ZMod p)` for prime `p ≥ 3`, obtained by specializing
the recursive hyperplane upper bound at `n = 2` with `maxAPFreeCard p 2 (ZMod p) = (p - 1) ^ 2`. -/
theorem maxAPFreeCard_three_le_radical {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (maxAPFreeCard p 3 (ZMod p) : ℝ) ≤
      (2 * (p : ℝ) ^ 5 - 4 * (p : ℝ) ^ 4 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 -
        Real.sqrt (8 * (p : ℝ) ^ 6 - 20 * (p : ℝ) ^ 5 + 17 * (p : ℝ) ^ 4 -
          12 * (p : ℝ) ^ 3 + 20 * (p : ℝ) ^ 2 - 16 * (p : ℝ) + 4)) /
        (2 * (p : ℝ) ^ 2) := by
  have h2 := maxAPFreeCard_succ_le hp hp le_rfl 2
  rw [maxAPFreeCard_prime_two, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h2
  refine h2.trans_eq ?_
  rw [show 2 * ((p : ℝ) ^ (2 + 1) - 1) * ((p : ℝ) - 1) ^ 2 + (p : ℝ) ^ 2 =
      2 * (p : ℝ) ^ 5 - 4 * (p : ℝ) ^ 4 + 2 * (p : ℝ) ^ 3 - (p : ℝ) ^ 2 + 4 * (p : ℝ) - 2 by ring,
    show 4 * ((p : ℝ) ^ (2 + 1) - 1) * ((p : ℝ) - 1) ^ 2 *
      ((p : ℝ) ^ 2 - ((p : ℝ) - 1) ^ 2) + (p : ℝ) ^ (2 * 2) =
      8 * (p : ℝ) ^ 6 - 20 * (p : ℝ) ^ 5 + 17 * (p : ℝ) ^ 4 -
        12 * (p : ℝ) ^ 3 + 20 * (p : ℝ) ^ 2 - 16 * (p : ℝ) + 4 by ring]

private lemma radical_poly_ge_sq {x : ℝ} (hx : 3 ≤ x) :
    (2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2) ^ 2 ≤
      8 * x ^ 6 - 20 * x ^ 5 + 17 * x ^ 4 - 12 * x ^ 3 + 20 * x ^ 2 - 16 * x + 4 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hexp : (2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2) ^ 2 =
      8 * x ^ 6 - 20 * x ^ 5 + (25 / 2) * x ^ 4 := by
    field_simp [(by positivity : Real.sqrt 2 ≠ 0)]; rw [hsq2]; ring
  have h43 : 0 ≤ (9 / 2) * x ^ 4 - 12 * x ^ 3 := by
    rw [show (9 / 2) * x ^ 4 - 12 * x ^ 3 = x ^ 2 * (x * ((9 / 2) * x - 12)) by ring]
    exact mul_nonneg (sq_nonneg x) (mul_nonneg (by linarith) (by linarith))
  nlinarith [sq_nonneg x]

/-- Simplified three-dimensional upper bound `r_p(𝔽_p^3) ≤ p^3 - 2p^2 - (√2 - 1)p + 2`
for every prime `p ≥ 3`. -/
theorem maxAPFreeCard_three_le_sqrt_two {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    (maxAPFreeCard p 3 (ZMod p) : ℝ) ≤
      (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (Real.sqrt 2 - 1) * (p : ℝ) + 2 := by
  let x : ℝ := p
  have hx : 3 ≤ x := by dsimp only [x]; exact_mod_cast hp
  have hx_pos : 0 < x := by linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hbase : 0 ≤ 2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2 := by
    rw [show 2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2 =
      x ^ 2 * (4 * x - 5) / Real.sqrt 2 by field_simp [hsqrt2_pos.ne']; rw [hsq2]; ring]
    exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) hsqrt2_pos.le
  have hsqrt_ge : 2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2 ≤
      Real.sqrt (8 * x ^ 6 - 20 * x ^ 5 + 17 * x ^ 4 -
        12 * x ^ 3 + 20 * x ^ 2 - 16 * x + 4) :=
    (Real.sqrt_sq hbase).symm.trans_le (Real.sqrt_le_sqrt (radical_poly_ge_sq hx))
  have hrad := maxAPFreeCard_three_le_radical hp
  have hstep1 : (2 * x ^ 5 - 4 * x ^ 4 + 2 * x ^ 3 - x ^ 2 + 4 * x - 2 -
        Real.sqrt (8 * x ^ 6 - 20 * x ^ 5 + 17 * x ^ 4 -
          12 * x ^ 3 + 20 * x ^ 2 - 16 * x + 4)) / (2 * x ^ 2) ≤
      x ^ 3 - 2 * x ^ 2 + x - 1 / 2 + 2 / x - 1 / x ^ 2 -
        Real.sqrt 2 * x + 5 / (2 * Real.sqrt 2) := by
    rw [← show (2 * x ^ 5 - 4 * x ^ 4 + 2 * x ^ 3 - x ^ 2 + 4 * x - 2 -
        (2 * Real.sqrt 2 * x ^ 3 - 5 / Real.sqrt 2 * x ^ 2)) / (2 * x ^ 2) =
      x ^ 3 - 2 * x ^ 2 + x - 1 / 2 + 2 / x - 1 / x ^ 2 -
        Real.sqrt 2 * x + 5 / (2 * Real.sqrt 2) by field_simp [hx_pos.ne', hsqrt2_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2x : 2 / x ≤ 2 / 3 := div_le_div_of_nonneg_left (by positivity) (by positivity) hx
  have h1x2 : 0 ≤ 1 / x ^ 2 := by positivity
  have hconst : -1 / 2 + 2 / 3 + 5 / (2 * Real.sqrt 2) ≤ 2 := by
    have h15 : 15 * Real.sqrt 2 ≤ 22 := by nlinarith [sq_nonneg (22 - 15 * Real.sqrt 2), hsq2]
    have hrew : 5 / (2 * Real.sqrt 2) = 5 * Real.sqrt 2 / 4 := by
      field_simp [hsqrt2_pos.ne']; rw [hsq2]; ring
    linarith
  exact hrad.trans (hstep1.trans (by linarith))

end Papers.arxiv_2310_03382

end
