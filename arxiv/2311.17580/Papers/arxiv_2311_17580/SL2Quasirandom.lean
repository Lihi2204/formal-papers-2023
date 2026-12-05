module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311_17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Quasirandomness and Triple-Product Expansion of $\mathrm{SL}(2, k)$

Self-contained proof of Frobenius's lower bound on the dimension of nontrivial complex
representations of $\mathrm{SL}(2, k)$ over a finite field $k$ and Gowers's triple-product
expansion lemma: if $A, B, C \subseteq \mathrm{SL}(2, k)$ satisfy
$\lvert \mathrm{SL}(2, k) \rvert^3 < \lfloor (\lvert k \rvert - 1) / 2 \rfloor \lvert A \rvert
\lvert B \rvert \lvert C \rvert$, then $A \cdot B \cdot C = \mathrm{SL}(2, k)$.

## Main declarations

- `Papers.arxiv_2311_17580.sl2_mul_mul_eq_univ_of_natCard_lt`: Gowers triple-product theorem
  for $\mathrm{SL}(2, k)$ over any finite field $k$.
-/

public section

open scoped BigOperators InnerProductSpace MatrixGroups Pointwise

namespace Papers.arxiv_2311_17580

section SL2Generators

variable {k : Type*} [Field k]

private def upperTransv (b : k) : SL(2, k) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lowerTransv (c : k) : SL(2, k) :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

private def weylMat : SL(2, k) :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private def diagMat (a : kˣ) : SL(2, k) :=
  ⟨!![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)], by simp [Matrix.det_fin_two]⟩

private lemma upperTransv_add (b₁ b₂ : k) :
    upperTransv (b₁ + b₂) = upperTransv b₁ * upperTransv b₂ := by
  apply Subtype.ext
  change (upperTransv (b₁ + b₂) : Matrix (Fin 2) (Fin 2) k) =
    (upperTransv b₁ : Matrix (Fin 2) (Fin 2) k) * (upperTransv b₂ : Matrix (Fin 2) (Fin 2) k)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTransv, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma upperTransv_zero : upperTransv (0 : k) = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTransv]

private lemma weylMat_mul_upperTransv_mul_inv (c : k) :
    weylMat * upperTransv (-c) * (weylMat (k := k))⁻¹ = lowerTransv c := by
  have h : weylMat * upperTransv (-c) = lowerTransv c * weylMat := by
    apply Subtype.ext
    change (weylMat (k := k)).1 * (upperTransv (-c)).1 = (lowerTransv c).1 * (weylMat (k := k)).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMat, upperTransv, lowerTransv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h, mul_inv_cancel_right]

private lemma weylMat_inv_eq :
    (weylMat (k := k))⁻¹ = upperTransv 1 * lowerTransv (-1) * upperTransv 1 := by
  have h : weylMat (k := k) * (upperTransv 1 * lowerTransv (-1) * upperTransv 1) = 1 := by
    apply Subtype.ext
    change (weylMat (k := k)).1 *
        (((upperTransv (1 : k)).1 * (lowerTransv (-1 : k)).1) * (upperTransv (1 : k)).1) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMat, upperTransv, lowerTransv, Matrix.mul_apply, Fin.sum_univ_two]
  exact (eq_inv_of_mul_eq_one_right h).symm

private lemma diagMat_inv_mul_upperTransv_mul (a : kˣ) (b : k) :
    (diagMat a)⁻¹ * upperTransv b * diagMat a =
      upperTransv (((a⁻¹ : kˣ) : k) ^ 2 * b) := by
  have h : upperTransv b * diagMat a = diagMat a * upperTransv (((a⁻¹ : kˣ) : k) ^ 2 * b) := by
    apply Subtype.ext
    change (upperTransv b).1 * (diagMat a).1 =
      (diagMat a).1 * (upperTransv (((a⁻¹ : kˣ) : k) ^ 2 * b)).1
    ext i j
    fin_cases i <;> fin_cases j
    · simp [diagMat, upperTransv, Matrix.mul_apply, Fin.sum_univ_two]
    · suffices b * (a : k)⁻¹ = (a : k) * (((a : k) ^ 2)⁻¹ * b) by
        simpa [diagMat, upperTransv, Matrix.mul_apply, Fin.sum_univ_two] using this
      rw [← inv_pow, sq]
      calc b * (a : k)⁻¹ = (a : k) * (a : k)⁻¹ * (a : k)⁻¹ * b := by
            rw [mul_inv_cancel₀ a.ne_zero, one_mul, mul_comm]
        _ = (a : k) * ((a : k)⁻¹ * (a : k)⁻¹ * b) := by ring
    · simp [diagMat, upperTransv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [diagMat, upperTransv, Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_assoc, h, inv_mul_cancel_left]

private lemma sl2_eq_of_c_ne_zero (g : SL(2, k)) (hc : g.1 1 0 ≠ 0) :
    g = upperTransv ((g.1 0 0 - 1) / g.1 1 0) * lowerTransv (g.1 1 0) *
      upperTransv ((g.1 1 1 - 1) / g.1 1 0) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  apply Subtype.ext
  change g.1 =
    ((upperTransv ((g.1 0 0 - 1) / g.1 1 0)).1 * (lowerTransv (g.1 1 0)).1) *
      (upperTransv ((g.1 1 1 - 1) / g.1 1 0)).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperTransv, lowerTransv, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hc]; ring
  · field_simp [hc]; linear_combination -hdet
  · field_simp [hc]; ring

private lemma sl2_subgroup_eq_top_of_upper_lower (H : Subgroup SL(2, k))
    (hu : ∀ b : k, upperTransv b ∈ H) (hl : ∀ c : k, lowerTransv c ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  by_cases hc : g.1 1 0 ≠ 0
  · rw [sl2_eq_of_c_ne_zero g hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  · push Not at hc
    have hdet : g.1 0 0 * g.1 1 1 = 1 := by
      have h : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]
        exact g.2
      rw [hc, mul_zero, sub_zero] at h
      exact h
    have ha : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hwg_c : (weylMat * g).1 1 0 ≠ 0 := by
      have hmul : (weylMat * g).1 1 0 = g.1 0 0 := by
        change ((weylMat (k := k)).1 * g.1) 1 0 = g.1 0 0
        simp [weylMat, Matrix.mul_apply, Fin.sum_univ_two]
      rwa [hmul]
    have hwg : weylMat * g ∈ H := by
      rw [sl2_eq_of_c_ne_zero (weylMat * g) hwg_c]
      exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
    have hwinv : (weylMat (k := k))⁻¹ ∈ H := by
      rw [weylMat_inv_eq]
      exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
    simpa [mul_assoc] using H.mul_mem hwinv hwg

end SL2Generators

section FrobeniusBound

private lemma card_squares_ge {k : Type*} [Field k] [Fintype k] [DecidableEq k] :
    (Fintype.card k - 1) / 2 ≤ (Finset.univ.image (fun a : kˣ ↦ a ^ 2)).card := by
  have hfiber : ∀ s ∈ Finset.univ.image (fun a : kˣ ↦ a ^ 2),
      (Finset.univ.filter (fun a : kˣ ↦ a ^ 2 = s)).card ≤ 2 := by
    intro s hs
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hs
    have hsub :
        Finset.univ.filter (fun a : kˣ ↦ a ^ 2 = a₀ ^ 2) ⊆ ({a₀, -a₀} : Finset kˣ) := by
      intro a ha
      have hsq : (a : k) ^ 2 = (a₀ : k) ^ 2 := by
        have h := congrArg Units.val (Finset.mem_filter.mp ha).2
        simpa using h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Units.ext h))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Units.ext h)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hle : Fintype.card kˣ ≤ 2 * (Finset.univ.image (fun a : kˣ ↦ a ^ 2)).card := by
    calc Fintype.card kˣ = (Finset.univ : Finset kˣ).card := rfl
      _ ≤ 2 * (Finset.univ.image (fun a : kˣ ↦ a ^ 2)).card :=
          Finset.card_le_mul_card_image Finset.univ 2 hfiber
  have hcard : Fintype.card kˣ = Fintype.card k - 1 := by
    classical
    simpa using Fintype.card_units (α := k)
  rw [hcard] at hle
  omega

private lemma linearIndependent_of_distinct_chars {k V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} (T : k → V →ₗ[ℂ] V) (ψ : ι → k → ℂ) (w : ι → V)
    (hw : ∀ i, w i ≠ 0) (heig : ∀ i b, T b (w i) = ψ i b • w i)
    (hdist : ∀ i j, i ≠ j → ∃ b, ψ i b ≠ ψ j b) :
    LinearIndependent ℂ w := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i hi
    by_cases hcard : s.card ≤ 1
    · have hs : s = {i} := by
        have h1 := Finset.card_le_one.mp hcard
        ext j
        exact ⟨fun hj ↦ Finset.mem_singleton.mpr (h1 j hj i hi),
          fun hj ↦ by rwa [Finset.mem_singleton.mp hj]⟩
      rw [hs, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hw i)
    · have hex : ∃ j ∈ s, j ≠ i := by
        by_contra h
        push Not at h
        have : s.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
          rw [h x hx, h y hy]
        omega
      obtain ⟨j, hj, hji⟩ := hex
      obtain ⟨b, hb⟩ := hdist i j hji.symm
      have hcomb : ∑ x ∈ s.erase j, (c x * (ψ x b - ψ j b)) • w x = 0 := by
        have h1 : T b (∑ x ∈ s, c x • w x) - ψ j b • (∑ x ∈ s, c x • w x) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_zero]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
        have hterm : ∀ x ∈ s,
            T b (c x • w x) - ψ j b • (c x • w x) = (c x * (ψ x b - ψ j b)) • w x := by
          intro x _
          rw [map_smul, heig x b, smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
        rw [Finset.sum_congr rfl hterm] at h1
        have hsplit := Finset.add_sum_erase s
          (fun x ↦ (c x * (ψ x b - ψ j b)) • w x) hj
        simp only [sub_self, mul_zero, zero_smul, zero_add] at hsplit
        rw [hsplit]
        exact h1
      have hsub : s.erase j ⊂ s := Finset.erase_ssubset hj
      have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      have hmul0 := ih (s.erase j) hsub (fun x ↦ c x * (ψ x b - ψ j b)) hcomb i hi'
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hb)

private lemma frobenius_sl2_dim_ge {k V : Type*} [Field k] [Fintype k]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : SL(2, k) →* (V ≃ₗᵢ[ℂ] V)) (hV : Nontrivial V)
    (hno_fix : ∀ v : V, (∀ g : SL(2, k), ρ g v = v) → v = 0) :
    (Fintype.card k - 1) / 2 ≤ Module.finrank ℂ V := by
  classical
  let W : Submodule ℂ V :=
    { carrier := {v : V | ∀ b : k, ρ (upperTransv b) v = v}
      add_mem' := fun {x y} hx hy b ↦ by simp [hx b, hy b]
      zero_mem' := fun b ↦ by simp
      smul_mem' := fun c {x} hx b ↦ by simp [hx b] }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    let K : Subgroup SL(2, k) := MonoidHom.ker ρ
    have hu : ∀ b : k, upperTransv b ∈ K := by
      intro b
      ext v
      have hv : v ∈ W := htop.symm ▸ Submodule.mem_top
      exact hv b
    have hl : ∀ c : k, lowerTransv c ∈ K := by
      intro c
      rw [← weylMat_mul_upperTransv_mul_inv c]
      exact (MonoidHom.normal_ker ρ).conj_mem _ (hu (-c)) weylMat
    have hKtop : K = ⊤ := sl2_subgroup_eq_top_of_upper_lower K hu hl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine hv (hno_fix v fun g ↦ ?_)
    have hg : g ∈ K := hKtop.symm ▸ Subgroup.mem_top g
    have h1 : ρ g = 1 := hg
    simp [h1]
  have hWperp_ne_bot : Wᗮ ≠ ⊥ := by
    intro hbot
    apply hW_ne_top
    rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
  have hWperp_inv : ∀ b : k, ∀ v ∈ Wᗮ, ρ (upperTransv b) v ∈ Wᗮ := by
    intro b v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have hu' : ρ (upperTransv b) u = u := hu b
    calc ⟪u, ρ (upperTransv b) v⟫_ℂ
        = ⟪ρ (upperTransv b) u, ρ (upperTransv b) v⟫_ℂ := by rw [hu']
      _ = ⟪u, v⟫_ℂ := (ρ (upperTransv b)).inner_map_map u v
      _ = 0 := hv u hu
  let P : ℕ → Prop := fun d ↦
    ∃ L : Submodule ℂ V, L ≤ Wᗮ ∧ L ≠ ⊥ ∧
      (∀ b : k, ∀ x ∈ L, ρ (upperTransv b) x ∈ L) ∧ Module.finrank ℂ L = d
  have hexP : ∃ d, P d :=
    ⟨Module.finrank ℂ Wᗮ, Wᗮ, le_rfl, hWperp_ne_bot, hWperp_inv, rfl⟩
  let d₀ := Nat.find hexP
  obtain ⟨L, hLW, hLne, hLinv, hLdim⟩ := Nat.find_spec hexP
  have hL_eig : ∀ b : k, ∃ μ : ℂ, ∀ x ∈ L, ρ (upperTransv b) x = μ • x := by
    intro b
    have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hLne
    let f : Module.End ℂ L :=
      (ρ (upperTransv b)).toLinearMap.restrict (fun x hx ↦ hLinv b x hx)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    let L' : Submodule ℂ V := (Module.End.eigenspace f μ).map L.subtype
    have hL'le : L' ≤ L := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hL'ne : L' ≠ ⊥ := by
      intro hbot
      have : Module.End.eigenspace f μ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hx' : (x : V) ∈ L' := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx'
        exact Subtype.ext hx'
      exact hμ this
    have hL'inv : ∀ b' : k, ∀ y ∈ L', ρ (upperTransv b') y ∈ L' := by
      rintro b' _ ⟨x, hx, rfl⟩
      refine ⟨⟨ρ (upperTransv b') x.1, hLinv b' x.1 x.2⟩, ?_, rfl⟩
      have hx' : f x = μ • x := Module.End.mem_eigenspace_iff.mp hx
      apply Module.End.mem_eigenspace_iff.mpr
      apply Subtype.ext
      have hcomm : upperTransv b * upperTransv b' = upperTransv b' * upperTransv b := by
        rw [← upperTransv_add, ← upperTransv_add, add_comm]
      have hxV : ρ (upperTransv b) x.1 = μ • x.1 := congrArg Subtype.val hx'
      calc (f ⟨ρ (upperTransv b') x.1, hLinv b' x.1 x.2⟩ : V)
          = ρ (upperTransv b) (ρ (upperTransv b') x.1) := rfl
        _ = ρ (upperTransv b * upperTransv b') x.1 := by rw [map_mul]; rfl
        _ = ρ (upperTransv b' * upperTransv b) x.1 := by rw [hcomm]
        _ = ρ (upperTransv b') (ρ (upperTransv b) x.1) := by rw [map_mul]; rfl
        _ = ρ (upperTransv b') (μ • x.1) := by rw [hxV]
        _ = μ • ρ (upperTransv b') x.1 := map_smul _ _ _
    have hdim_ge : d₀ ≤ Module.finrank ℂ L' :=
      Nat.find_min' hexP ⟨L', hL'le.trans hLW, hL'ne, hL'inv, rfl⟩
    have hdim_le : Module.finrank ℂ L' ≤ d₀ := (Submodule.finrank_mono hL'le).trans_eq hLdim
    have hL'eq : L' = L := Submodule.eq_of_le_of_finrank_eq hL'le (by omega)
    refine ⟨μ, fun x hx ↦ ?_⟩
    rw [← hL'eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hy)
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  let χ : k → ℂ := fun b ↦ Classical.choose (hL_eig b)
  have hχ : ∀ b : k, ρ (upperTransv b) v = χ b • v := fun b ↦
    Classical.choose_spec (hL_eig b) v hvL
  have hχ_add : ∀ b₁ b₂ : k, χ (b₁ + b₂) = χ b₁ * χ b₂ := by
    intro b₁ b₂
    have h1 : χ (b₁ + b₂) • v = (χ b₁ * χ b₂) • v := by
      calc χ (b₁ + b₂) • v = ρ (upperTransv (b₁ + b₂)) v := (hχ _).symm
        _ = ρ (upperTransv b₁ * upperTransv b₂) v := by rw [upperTransv_add]
        _ = ρ (upperTransv b₁) (ρ (upperTransv b₂) v) := by rw [map_mul]; rfl
        _ = ρ (upperTransv b₁) (χ b₂ • v) := by rw [hχ b₂]
        _ = χ b₂ • (χ b₁ • v) := by rw [map_smul, hχ b₁]
        _ = (χ b₁ * χ b₂) • v := by rw [smul_smul, mul_comm]
    exact smul_left_injective ℂ hv0 h1
  have hχ_zero : χ 0 = 1 := by
    have h1 : χ 0 • v = (1 : ℂ) • v := by
      rw [← hχ 0, upperTransv_zero, map_one, one_smul]; rfl
    exact smul_left_injective ℂ hv0 h1
  have hχ_nontriv : ∃ b₀ : k, χ b₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have hvW : v ∈ W := fun b ↦ by rw [hχ b, hall b, one_smul]
    have hvWperp : v ∈ Wᗮ := hLW hvL
    have hinner : ⟪v, v⟫_ℂ = 0 := (Submodule.mem_orthogonal W v).mp hvWperp v hvW
    exact hv0 (inner_self_eq_zero.mp hinner)
  obtain ⟨b₀, hb₀⟩ := hχ_nontriv
  let S : Finset kˣ := Finset.univ.image (fun a : kˣ ↦ a ^ 2)
  let rootS : S → kˣ := fun s ↦ Classical.choose (Finset.mem_image.mp s.2)
  have hrootS : ∀ s : S, (rootS s) ^ 2 = s.1 := fun s ↦
    (Classical.choose_spec (Finset.mem_image.mp s.2)).2
  let w : S → V := fun s ↦ ρ (diagMat (rootS s)) v
  let ψ : S → k → ℂ := fun s b ↦ χ (((s.1⁻¹ : kˣ) : k) * b)
  have hw0 : ∀ s : S, w s ≠ 0 := by
    intro s hs
    exact hv0 ((ρ (diagMat (rootS s))).injective (by simpa [w] using hs))
  have heig : ∀ s : S, ∀ b : k, (ρ (upperTransv b)).toLinearMap (w s) = ψ s b • w s := by
    intro s b
    have hinv_sq : (((rootS s)⁻¹ : kˣ) : k) ^ 2 = ((s.1⁻¹ : kˣ) : k) := by
      have : ((rootS s)⁻¹) ^ 2 = s.1⁻¹ := by rw [inv_pow, hrootS s]
      simpa using congrArg Units.val this
    let d := diagMat (rootS s)
    calc ρ (upperTransv b) (ρ d v)
        = ρ (upperTransv b * d) v := by rw [map_mul]; rfl
      _ = ρ (d * (d⁻¹ * upperTransv b * d)) v := by simp [mul_assoc]
      _ = ρ d (ρ (upperTransv (((s.1⁻¹ : kˣ) : k) * b)) v) := by
          rw [diagMat_inv_mul_upperTransv_mul, hinv_sq, map_mul]; rfl
      _ = ρ d (ψ s b • v) := by rw [hχ]
      _ = ψ s b • w s := map_smul _ _ _
  have hdist : ∀ s₁ s₂ : S, s₁ ≠ s₂ → ∃ b : k, ψ s₁ b ≠ ψ s₂ b := by
    intro s₁ s₂ hne
    let c₁ : k := ((s₁.1⁻¹ : kˣ) : k)
    let c₂ : k := ((s₂.1⁻¹ : kˣ) : k)
    have hdiff : c₁ - c₂ ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      apply inv_injective
      exact Units.ext (sub_eq_zero.mp h0)
    refine ⟨(c₁ - c₂)⁻¹ * b₀, ?_⟩
    intro heq
    set x := c₁ * ((c₁ - c₂)⁻¹ * b₀)
    set y := c₂ * ((c₁ - c₂)⁻¹ * b₀)
    have hxy : x = b₀ + y := by
      dsimp only [x, y]
      have h1 : (c₁ - c₂) * ((c₁ - c₂)⁻¹ * b₀) = b₀ := by
        rw [← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
      linear_combination h1
    have hχy_ne : χ y ≠ 0 := by
      intro hy0
      have := hχ_add y (-y)
      rw [add_neg_cancel, hχ_zero, hy0, zero_mul] at this
      exact one_ne_zero this
    have hmul : χ b₀ * χ y = 1 * χ y := by
      rw [one_mul, ← hχ_add, ← hxy]
      exact heq
    exact hb₀ (mul_right_cancel₀ hχy_ne hmul)
  have hli : LinearIndependent ℂ w :=
    linearIndependent_of_distinct_chars (fun b ↦ (ρ (upperTransv b)).toLinearMap) ψ w
      hw0 heig hdist
  have hle : Fintype.card S ≤ Module.finrank ℂ V := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hle
  exact card_squares_ge.trans hle

end FrobeniusBound

section GowersLemma

variable {G : Type*} [Group G] [Fintype G]

private def rightReg (g : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun x ↦ f (x * g))
  invFun f := WithLp.toLp 2 (fun x ↦ f (x * g⁻¹))
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  norm_map' f := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x ↦ by simp

private def meanZeroSubspace (G : Type*) [Fintype G] : Submodule ℂ (EuclideanSpace ℂ G) where
  carrier := {f | ∑ x : G, f x = 0}
  add_mem' {f₁ f₂} h₁ h₂ := by
    change ∑ x : G, (f₁ x + f₂ x) = 0
    change ∑ x : G, f₁ x = 0 at h₁
    change ∑ x : G, f₂ x = 0 at h₂
    rw [Finset.sum_add_distrib, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ x : G, c * f x = 0
    change ∑ x : G, f x = 0 at hf
    rw [← Finset.mul_sum, hf, mul_zero]

private def convOp (A : Finset G) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun y ↦ ∑ a ∈ A, f (a⁻¹ * y))
  map_add' f₁ f₂ := by ext y; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext y; simp [Finset.mul_sum]

private def convOpAdj (A : Finset G) : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G where
  toFun f := WithLp.toLp 2 (fun z ↦ ∑ a ∈ A, f (a * z))
  map_add' f₁ f₂ := by ext z; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext z; simp [Finset.mul_sum]

private lemma inner_convOp (A : Finset G) (u v : EuclideanSpace ℂ G) :
    ⟪u, convOp A v⟫_ℂ = ⟪convOpAdj A u, v⟫_ℂ := by
  simp only [PiLp.inner_apply, convOp, convOpAdj, LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, starRingEnd_apply]
  calc ∑ y : G, (∑ a ∈ A, v (a⁻¹ * y)) * star (u y)
      = ∑ a ∈ A, ∑ y : G, v (a⁻¹ * y) * star (u y) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ a ∈ A, ∑ z : G, v z * star (u (a * z)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun y ↦ by simp
    _ = ∑ z : G, v z * star (∑ a ∈ A, u (a * z)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [star_sum, Finset.mul_sum]

private lemma inner_convOpAdj (A : Finset G) (u v : EuclideanSpace ℂ G) :
    ⟪u, convOpAdj A v⟫_ℂ = ⟪convOp A u, v⟫_ℂ := by
  calc ⟪u, convOpAdj A v⟫_ℂ
      = starRingEnd ℂ ⟪convOpAdj A v, u⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪v, convOp A u⟫_ℂ := by rw [inner_convOp]
    _ = ⟪convOp A u, v⟫_ℂ := inner_conj_symm _ _

private lemma convOp_comm_rightReg (A : Finset G) (g : G) (f : EuclideanSpace ℂ G) :
    convOp A (rightReg g f) = rightReg g (convOp A f) := by
  ext y
  simp [convOp, rightReg, mul_assoc]

private lemma convOpAdj_comm_rightReg (A : Finset G) (g : G) (f : EuclideanSpace ℂ G) :
    convOpAdj A (rightReg g f) = rightReg g (convOpAdj A f) := by
  ext z
  simp [convOpAdj, rightReg, mul_assoc]

private lemma convOp_mem_meanZero (A : Finset G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ meanZeroSubspace G) : convOp A f ∈ meanZeroSubspace G := by
  change ∑ y : G, ∑ a ∈ A, f (a⁻¹ * y) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have heq : ∑ y : G, f (a⁻¹ * y) = ∑ z : G, f z :=
    Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun _ ↦ rfl
  rw [heq]
  exact hf

private lemma convOpAdj_mem_meanZero (A : Finset G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ meanZeroSubspace G) : convOpAdj A f ∈ meanZeroSubspace G := by
  change ∑ z : G, ∑ a ∈ A, f (a * z) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have heq : ∑ z : G, f (a * z) = ∑ y : G, f y :=
    Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ ↦ rfl
  rw [heq]
  exact hf

private lemma rightReg_mem_meanZero (g : G) {f : EuclideanSpace ℂ G}
    (hf : f ∈ meanZeroSubspace G) : rightReg g f ∈ meanZeroSubspace G := by
  change ∑ x : G, f (x * g) = 0
  have heq : ∑ x : G, f (x * g) = ∑ y : G, f y :=
    Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ ↦ rfl
  rw [heq]
  exact hf

private lemma indicator_decomp (S : Finset G) :
    open scoped Classical in
    let indS : EuclideanSpace ℂ G := WithLp.toLp 2 (fun x ↦ if x ∈ S then (1 : ℂ) else 0)
    let cS : ℂ := (S.card : ℂ) / (Fintype.card G : ℂ)
    let fS : EuclideanSpace ℂ G := indS - WithLp.toLp 2 (fun _ : G ↦ cS)
    fS ∈ meanZeroSubspace G ∧ ‖fS‖ ^ 2 ≤ (S.card : ℝ) := by
  classical
  intro indS cS fS
  have hGpos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfS_mem : fS ∈ meanZeroSubspace G := by
    change ∑ x : G, (indS x - cS) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hind : ∑ x : G, indS x = (S.card : ℂ) := by
      simp [indS]
    rw [hind]
    dsimp only [cS]
    field_simp [hGpos]
    ring
  have hconst_orth : ⟪fS, WithLp.toLp 2 (fun _ : G ↦ cS)⟫_ℂ = 0 := by
    rw [inner_eq_zero_symm, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply]
    rw [← Finset.sum_mul]
    have h0 : ∑ x : G, fS x = 0 := hfS_mem
    simp [h0]
  have hpyth : ‖fS‖ ^ 2 + ‖WithLp.toLp 2 (fun _ : G ↦ cS)‖ ^ 2 = ‖indS‖ ^ 2 := by
    have hadd : fS + WithLp.toLp 2 (fun _ : G ↦ cS) = indS := sub_add_cancel _ _
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero fS
      (WithLp.toLp 2 (fun _ : G ↦ cS)) hconst_orth
    rw [hadd] at h
    nlinarith [sq ‖indS‖, sq ‖fS‖, sq ‖WithLp.toLp 2 (fun _ : G ↦ cS)‖]
  have hind_norm : ‖indS‖ ^ 2 = (S.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : G, ‖indS x‖ ^ 2 = if x ∈ S then (1 : ℝ) else 0 := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [indS, hx]
    simp [hterm]
  exact ⟨hfS_mem, by linarith [sq_nonneg ‖WithLp.toLp 2 (fun _ : G ↦ cS)‖]⟩

private lemma bessel_convOp_sum_le (A : Finset G) {n : ℕ}
    (u : Fin n → EuclideanSpace ℂ G) (hu : Orthonormal ℂ u) :
    ∑ i : Fin n, ‖convOp A (u i)‖ ^ 2 ≤ (A.card : ℝ) * (Fintype.card G : ℝ) := by
  classical
  let t : G → EuclideanSpace ℂ G := fun y ↦
    WithLp.toLp 2 (fun z : G ↦ if y * z⁻¹ ∈ A then (1 : ℂ) else 0)
  have hconv_eq : ∀ y : G, ∀ i : Fin n, ⟪t y, u i⟫_ℂ = convOp A (u i) y := by
    intro y i
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, t, convOp, LinearMap.coe_mk, AddHom.coe_mk]
    have hfilter : ∑ z : G, u i z * star (if y * z⁻¹ ∈ A then (1 : ℂ) else 0) =
        ∑ z ∈ Finset.univ.filter (fun z : G ↦ y * z⁻¹ ∈ A), u i z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h : y * z⁻¹ ∈ A <;> simp [h]
    rw [hfilter]
    refine Finset.sum_bij (fun z _ ↦ y * z⁻¹) ?_ ?_ ?_ ?_
    · intro z hz; exact (Finset.mem_filter.mp hz).2
    · intro z₁ _ z₂ _ h
      exact inv_injective (mul_left_cancel h)
    · intro a ha
      refine ⟨a⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [mul_assoc] using ha
      · simp
    · intro z _
      simp [mul_assoc]
  have ht_norm : ∀ y : G, ‖t y‖ ^ 2 = (A.card : ℝ) := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ z : G, ‖t y z‖ ^ 2 = if y * z⁻¹ ∈ A then (1 : ℝ) else 0 := by
      intro z
      by_cases h : y * z⁻¹ ∈ A <;> simp [t, h]
    simp_rw [hterm, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun z : G ↦ y * z⁻¹ ∈ A)).card = A.card := by
      refine Finset.card_bij (fun z _ ↦ y * z⁻¹) ?_ ?_ ?_
      · intro z hz; exact (Finset.mem_filter.mp hz).2
      · intro z₁ _ z₂ _ h; exact inv_injective (mul_left_cancel h)
      · intro a ha
        refine ⟨a⁻¹ * y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [mul_assoc] using ha
    exact_mod_cast hcard
  calc ∑ i : Fin n, ‖convOp A (u i)‖ ^ 2
      = ∑ i : Fin n, ∑ y : G, ‖convOp A (u i) y‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.norm_sq_eq _
    _ = ∑ y : G, ∑ i : Fin n, ‖⟪t y, u i⟫_ℂ‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hconv_eq y i]
    _ ≤ ∑ y : G, ‖t y‖ ^ 2 := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          simpa [norm_inner_symm] using hu.sum_inner_products_le (t y)
    _ = ∑ _y : G, (A.card : ℝ) := Finset.sum_congr rfl fun y _ ↦ ht_norm y
    _ = (A.card : ℝ) * (Fintype.card G : ℝ) := by simp [mul_comm]

private lemma gowers_triple_product {D : ℕ}
    (hD : ∀ E : Submodule ℂ (EuclideanSpace ℂ G),
      E ≤ meanZeroSubspace G → E ≠ ⊥ →
      (∀ g : G, ∀ v ∈ E, rightReg g v ∈ E) → D ≤ Module.finrank ℂ E)
    {A B C : Finset G}
    (hcard : (Fintype.card G : ℝ) ^ 3 < (D : ℝ) * A.card * B.card * C.card) :
    (A : Set G) * (B : Set G) * (C : Set G) = Set.univ := by
  classical
  by_contra hne
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_pos : (0 : ℝ) < (D : ℝ) * A.card * B.card * C.card :=
    lt_trans (pow_pos hGpos 3) hcard
  have hApos : (0 : ℝ) < A.card := by
    by_contra hle; push Not at hle
    have h0 : (A.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    simp [h0] at hprod_pos
  have hBpos : (0 : ℝ) < B.card := by
    by_contra hle; push Not at hle
    have h0 : (B.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    simp [h0] at hprod_pos
  have hCpos : (0 : ℝ) < C.card := by
    by_contra hle; push Not at hle
    have h0 : (C.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    simp [h0] at hprod_pos
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ (A : Set G) * (B : Set G) * (C : Set G) := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_iff_forall.mpr hall)
  let S : Finset G := C.image (fun c ↦ x * c⁻¹)
  have hScard : S.card = C.card :=
    Finset.card_image_of_injective C fun c₁ c₂ h ↦ inv_injective (mul_left_cancel h)
  have hdisj : ∀ a ∈ A, ∀ b ∈ B, a * b ∉ S := by
    intro a ha b hb hab
    obtain ⟨c, hc, hxc⟩ := Finset.mem_image.mp hab
    apply hx
    have hprod : a * b * c = x := by rw [← hxc, mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, hprod⟩
  let indB : EuclideanSpace ℂ G := WithLp.toLp 2 (fun y ↦ if y ∈ B then (1 : ℂ) else 0)
  let indS : EuclideanSpace ℂ G := WithLp.toLp 2 (fun y ↦ if y ∈ S then (1 : ℂ) else 0)
  have hinner0 : ⟪indS, convOp A indB⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp only [RCLike.inner_apply, starRingEnd_apply, indS, convOp, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte, star_one, mul_one]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hnotB : a⁻¹ * y ∉ B := fun hB ↦
        hdisj a ha (a⁻¹ * y) hB (by simpa [mul_assoc] using hy)
      simp [indB, hnotB]
    · simp [hy]
  let cB : ℂ := (B.card : ℂ) / (Fintype.card G : ℂ)
  let cS : ℂ := (S.card : ℂ) / (Fintype.card G : ℂ)
  let uB : EuclideanSpace ℂ G := WithLp.toLp 2 (fun _ : G ↦ cB)
  let uS : EuclideanSpace ℂ G := WithLp.toLp 2 (fun _ : G ↦ cS)
  let fB : EuclideanSpace ℂ G := indB - uB
  let fS : EuclideanSpace ℂ G := indS - uS
  obtain ⟨hfB_mem, hfB_norm⟩ := indicator_decomp B
  obtain ⟨hfS_mem, hfS_norm⟩ := indicator_decomp S
  have hconv_uB : convOp A uB = WithLp.toLp 2 (fun _ : G ↦ (A.card : ℂ) * cB) := by
    ext y; simp [convOp, uB]
  have hinner_uS_fB : ⟪uS, convOp A fB⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, uS]
    rw [← Finset.sum_mul]
    have h0 : ∑ y : G, convOp A fB y = 0 := convOp_mem_meanZero A hfB_mem
    simp [h0]
  have hinner_fS_uB : ⟪fS, convOp A uB⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, hconv_uB]
    rw [← Finset.mul_sum, ← star_sum]
    have h0 : ∑ y : G, fS y = 0 := hfS_mem
    simp [h0]
  have hinner_uS_uB :
      ⟪uS, convOp A uB⟫_ℂ = ((A.card : ℂ) * B.card * C.card) / (Fintype.card G : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, uS, hconv_uB, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hcS_star : star cS = (C.card : ℂ) / (Fintype.card G : ℂ) := by
      dsimp only [cS]
      rw [hScard, Complex.star_def, map_div₀, map_natCast, map_natCast]
    rw [hcS_star]
    dsimp only [cB]
    have hGc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hGc]
  have hsplit :
      ⟪indS, convOp A indB⟫_ℂ = ⟪uS, convOp A uB⟫_ℂ + ⟪fS, convOp A fB⟫_ℂ := by
    have hB_eq : indB = uB + fB := (add_sub_cancel _ _).symm
    have hS_eq : indS = uS + fS := (add_sub_cancel _ _).symm
    rw [hB_eq, hS_eq, map_add, inner_add_left, inner_add_right, inner_add_right,
      hinner_uS_fB, hinner_fS_uB]
    ring
  have hratio_pos : (0 : ℝ) < (A.card : ℝ) * B.card * C.card / Fintype.card G :=
    div_pos (mul_pos (mul_pos hApos hBpos) hCpos) hGpos
  have hnorm_inner :
      (A.card : ℝ) * B.card * C.card / Fintype.card G = ‖⟪fS, convOp A fB⟫_ℂ‖ := by
    have hneg : ⟪fS, convOp A fB⟫_ℂ = -⟪uS, convOp A uB⟫_ℂ := by
      rw [hinner0] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit.symm
    rw [hneg, norm_neg, hinner_uS_uB]
    have hcast : ((A.card : ℂ) * B.card * C.card) / (Fintype.card G : ℂ) =
        (((A.card : ℝ) * B.card * C.card / (Fintype.card G : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_of_nonneg hratio_pos.le]
  have hCS :
      ((A.card : ℝ) * B.card * C.card / Fintype.card G) ^ 2 ≤
        (C.card : ℝ) * ‖convOp A fB‖ ^ 2 := by
    have h1 : ‖⟪fS, convOp A fB⟫_ℂ‖ ≤ ‖fS‖ * ‖convOp A fB‖ :=
      norm_inner_le_norm _ _
    rw [← hnorm_inner] at h1
    have hsq : ((A.card : ℝ) * B.card * C.card / Fintype.card G) ^ 2 ≤
        (‖fS‖ * ‖convOp A fB‖) ^ 2 :=
      pow_le_pow_left₀ hratio_pos.le h1 2
    rw [mul_pow] at hsq
    have hfS_C : ‖fS‖ ^ 2 ≤ (C.card : ℝ) := hScard ▸ hfS_norm
    exact hsq.trans (mul_le_mul_of_nonneg_right hfS_C (sq_nonneg _))
  have hfB_ne0 : fB ≠ 0 := by
    intro h0
    simp only [h0, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at hCS
    linarith [pow_pos hratio_pos 2]
  let V₀ := meanZeroSubspace G
  let M : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G := (convOpAdj A).comp (convOp A)
  have hM_inv : ∀ v ∈ V₀, M v ∈ V₀ := fun v hv ↦
    convOpAdj_mem_meanZero A (convOp_mem_meanZero A hv)
  let M₀ : Module.End ℂ V₀ := M.restrict hM_inv
  have hM₀_symm : M₀.IsSymmetric := by
    intro u v
    change ⟪convOpAdj A (convOp A u.1), v.1⟫_ℂ = ⟪u.1, convOpAdj A (convOp A v.1)⟫_ℂ
    rw [← inner_convOp A (convOp A u.1) v.1, inner_convOpAdj A u.1 (convOp A v.1)]
  let n : ℕ := Module.finrank ℂ V₀
  have hV₀_nt : Nontrivial V₀ :=
    Submodule.nontrivial_iff_ne_bot.mpr fun hbot ↦ by
      have hmem : fB ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ G)) := hbot ▸ hfB_mem
      rw [Submodule.mem_bot] at hmem
      exact hfB_ne0 hmem
  have hn_pos : 0 < n := Module.finrank_pos
  let b : OrthonormalBasis (Fin n) ℂ V₀ := hM₀_symm.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hM₀_symm.eigenvalues rfl
  have hev_eq : ∀ i : Fin n, ev i = ‖convOp A (b i).1‖ ^ 2 := by
    intro i
    have h1 : ⟪(b i).1, M (b i).1⟫_ℂ = (ev i : ℂ) := by
      have happ : M₀ (b i) = (ev i : ℂ) • b i := hM₀_symm.apply_eigenvectorBasis rfl i
      have hsub : ⟪b i, M₀ (b i)⟫_ℂ = (ev i : ℂ) := by
        rw [happ, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        simp
      exact hsub
    have h2 : ⟪(b i).1, M (b i).1⟫_ℂ = (‖convOp A (b i).1‖ ^ 2 : ℂ) := by
      dsimp only [M, LinearMap.comp_apply]
      rw [inner_convOpAdj A (b i).1 (convOp A (b i).1), inner_self_eq_norm_sq_to_K]
      simp
    exact_mod_cast (h1.symm.trans h2)
  let lmax : ℝ := ev ⟨0, hn_pos⟩
  have hlmax0 : 0 ≤ lmax := by
    rw [show lmax = ev ⟨0, hn_pos⟩ from rfl, hev_eq]
    exact sq_nonneg _
  have hTfB_le : ‖convOp A fB‖ ^ 2 ≤ lmax * (B.card : ℝ) := by
    let vB : V₀ := ⟨fB, hfB_mem⟩
    have hnorm_eq : (‖convOp A fB‖ ^ 2 : ℂ) = ⟪vB, M₀ vB⟫_ℂ := by
      change (‖convOp A fB‖ ^ 2 : ℂ) = ⟪fB, convOpAdj A (convOp A fB)⟫_ℂ
      rw [inner_convOpAdj A fB (convOp A fB), inner_self_eq_norm_sq_to_K]
      simp
    have hsum_eq : ⟪vB, M₀ vB⟫_ℂ =
        ∑ i : Fin n, (ev i : ℂ) * (‖b.repr vB i‖ ^ 2 : ℂ) := by
      rw [← b.repr.inner_map_map vB (M₀ vB), PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : b.repr (M₀ vB) i = (ev i : ℂ) * b.repr vB i :=
        hM₀_symm.eigenvectorBasis_apply_self_apply rfl vB i
      rw [RCLike.inner_apply, hrepr, starRingEnd_apply]
      have hmul : (b.repr vB i) * star (b.repr vB i) = (‖b.repr vB i‖ ^ 2 : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      calc (ev i : ℂ) * b.repr vB i * star (b.repr vB i)
          = (ev i : ℂ) * (b.repr vB i * star (b.repr vB i)) := by ring
        _ = (ev i : ℂ) * (‖b.repr vB i‖ ^ 2 : ℂ) := by rw [hmul]
    have hreal : ‖convOp A fB‖ ^ 2 = ∑ i : Fin n, ev i * ‖b.repr vB i‖ ^ 2 := by
      have h := congrArg Complex.re (hnorm_eq.trans hsum_eq)
      have hlhs : ((‖convOp A fB‖ ^ 2 : ℝ) : ℂ).re = ‖convOp A fB‖ ^ 2 :=
        Complex.ofReal_re _
      have hrhs : (∑ i : Fin n, (ev i : ℂ) * ((‖b.repr vB i‖ ^ 2 : ℝ) : ℂ)).re =
          ∑ i : Fin n, ev i * ‖b.repr vB i‖ ^ 2 := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [Complex.ofReal_pow] at hlhs hrhs
      exact hlhs.symm.trans (h.trans hrhs)
    rw [hreal]
    have hle_sum : ∑ i : Fin n, ev i * ‖b.repr vB i‖ ^ 2 ≤
        ∑ i : Fin n, lmax * ‖b.repr vB i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ev i ≤ lmax := hM₀_symm.eigenvalues_antitone rfl (Nat.zero_le i.1)
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    have hparseval : ∑ i : Fin n, ‖b.repr vB i‖ ^ 2 = ‖fB‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq (b.repr vB), b.repr.norm_map]
      rfl
    calc ∑ i : Fin n, ev i * ‖b.repr vB i‖ ^ 2
        ≤ lmax * ∑ i : Fin n, ‖b.repr vB i‖ ^ 2 := by
            rw [Finset.mul_sum]; exact hle_sum
      _ = lmax * ‖fB‖ ^ 2 := by rw [hparseval]
      _ ≤ lmax * (B.card : ℝ) := mul_le_mul_of_nonneg_left hfB_norm hlmax0
  let E : Submodule ℂ (EuclideanSpace ℂ G) :=
    (Module.End.eigenspace M₀ (lmax : ℂ)).map V₀.subtype
  have hE_le : E ≤ V₀ := by
    rintro _ ⟨v, _, rfl⟩; exact v.2
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hmem : (b ⟨0, hn_pos⟩ : EuclideanSpace ℂ G) ∈ E :=
      ⟨b ⟨0, hn_pos⟩,
        (hM₀_symm.hasEigenvector_eigenvectorBasis rfl ⟨0, hn_pos⟩).1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := b.orthonormal.1 ⟨0, hn_pos⟩
    have h0 : b ⟨0, hn_pos⟩ = 0 := Subtype.ext hmem
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hE_inv : ∀ g : G, ∀ v ∈ E, rightReg g v ∈ E := by
    rintro g _ ⟨v, hv, rfl⟩
    refine ⟨⟨rightReg g v.1, rightReg_mem_meanZero g v.2⟩, ?_, rfl⟩
    have hv' : M₀ v = (lmax : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    have hvV : M v.1 = (lmax : ℂ) • v.1 := congrArg Subtype.val hv'
    change M (rightReg g v.1) = (lmax : ℂ) • rightReg g v.1
    dsimp only [M, LinearMap.comp_apply] at hvV ⊢
    rw [convOp_comm_rightReg, convOpAdj_comm_rightReg, hvV, map_smul]
  have hD_le_E : D ≤ Module.finrank ℂ E := hD E hE_le hE_ne hE_inv
  have hE_dim :
      Module.finrank ℂ E = (Finset.univ.filter (fun i : Fin n ↦ ev i = lmax)).card := by
    rw [Submodule.finrank_map_subtype_eq]
    simpa [ev, Complex.ofReal_inj] using
      (hM₀_symm.card_filter_eigenvalues_eq rfl (lmax : ℂ)).symm
  have hD_lmax : (D : ℝ) * lmax ≤ (A.card : ℝ) * (Fintype.card G : ℝ) := by
    have hfilt : (D : ℝ) * lmax ≤ ∑ i : Fin n, ev i := by
      have hcard_le :
          (D : ℝ) ≤ ((Finset.univ.filter (fun i : Fin n ↦ ev i = lmax)).card : ℝ) := by
        exact_mod_cast (hE_dim ▸ hD_le_E)
      calc (D : ℝ) * lmax
          ≤ ((Finset.univ.filter (fun i : Fin n ↦ ev i = lmax)).card : ℝ) * lmax :=
            mul_le_mul_of_nonneg_right hcard_le hlmax0
        _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ ev i = lmax), lmax := by simp
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ev i = lmax), ev i :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.symm
        _ ≤ ∑ i : Fin n, ev i :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ by rw [hev_eq]; exact sq_nonneg _
    have hu_orth : Orthonormal ℂ (fun i : Fin n ↦ (b i).1) := b.orthonormal
    have hbessel : ∑ i : Fin n, ev i ≤ (A.card : ℝ) * (Fintype.card G : ℝ) := by
      simpa [hev_eq] using bessel_convOp_sum_le A (fun i : Fin n ↦ (b i).1) hu_orth
    exact hfilt.trans hbessel
  have hfinal : (D : ℝ) * A.card * B.card * C.card ≤ (Fintype.card G : ℝ) ^ 3 := by
    have h1 : ((A.card : ℝ) * B.card * C.card / Fintype.card G) ^ 2 ≤
        (C.card : ℝ) * (lmax * (B.card : ℝ)) :=
      hCS.trans (mul_le_mul_of_nonneg_left hTfB_le (Nat.cast_nonneg _))
    have h2 : (D : ℝ) * ((A.card : ℝ) * B.card * C.card) ^ 2 ≤
        (D : ℝ) * lmax * B.card * C.card * (Fintype.card G : ℝ) ^ 2 := by
      have h1' : ((A.card : ℝ) * B.card * C.card) ^ 2 ≤
          lmax * B.card * C.card * (Fintype.card G : ℝ) ^ 2 := by
        rw [div_pow, div_le_iff₀ (pow_pos hGpos 2)] at h1
        linarith
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      nlinarith
    have h3 : (D : ℝ) * lmax * B.card * C.card * (Fintype.card G : ℝ) ^ 2 ≤
        (A.card : ℝ) * B.card * C.card * (Fintype.card G : ℝ) ^ 3 := by
      have hBCG : 0 ≤ (B.card : ℝ) * C.card * (Fintype.card G : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right hD_lmax hBCG
      linarith
    have h4 : (D : ℝ) * ((A.card : ℝ) * B.card * C.card) ^ 2 ≤
        (A.card : ℝ) * B.card * C.card * (Fintype.card G : ℝ) ^ 3 := h2.trans h3
    have hABC_pos : (0 : ℝ) < A.card * B.card * C.card := mul_pos (mul_pos hApos hBpos) hCpos
    nlinarith
  linarith

end GowersLemma

/-- **Gowers triple-product theorem for $\mathrm{SL}(2, k)$.** If $A, B, C \subseteq
\mathrm{SL}(2, k)$ over a finite field $k$ satisfy
$\lvert \mathrm{SL}(2, k) \rvert^3 < \lfloor (\lvert k \rvert - 1) / 2 \rfloor
\lvert A \rvert \lvert B \rvert \lvert C \rvert$, then $A \cdot B \cdot C = \mathrm{Set.univ}$. -/
theorem sl2_mul_mul_eq_univ_of_natCard_lt {k : Type*} [Field k] [Fintype k]
    {A B C : Set SL(2, k)}
    (h : (Nat.card SL(2, k) : ℝ) ^ 3 <
      (((Fintype.card k - 1) / 2 : ℕ) : ℝ) * A.ncard * B.ncard * C.ncard) :
    A * B * C = Set.univ := by
  classical
  have hD : ∀ E : Submodule ℂ (EuclideanSpace ℂ SL(2, k)),
      E ≤ meanZeroSubspace SL(2, k) → E ≠ ⊥ →
      (∀ g : SL(2, k), ∀ v ∈ E, rightReg g v ∈ E) →
      (Fintype.card k - 1) / 2 ≤ Module.finrank ℂ E := by
    intro E hEV hEne hEinv
    let ρ : SL(2, k) →* (E ≃ₗᵢ[ℂ] E) :=
      { toFun := fun g ↦
          { toFun := fun v ↦ ⟨rightReg g v.1, hEinv g v.1 v.2⟩
            invFun := fun v ↦ ⟨rightReg g⁻¹ v.1, hEinv g⁻¹ v.1 v.2⟩
            left_inv := fun v ↦ Subtype.ext <| by ext x; simp [rightReg]
            right_inv := fun v ↦ Subtype.ext <| by ext x; simp [rightReg]
            map_add' := fun u v ↦ Subtype.ext (map_add (rightReg g) u.1 v.1)
            map_smul' := fun c v ↦ Subtype.ext (map_smul (rightReg g) c v.1)
            norm_map' := fun v ↦ (rightReg g).norm_map v.1 }
        map_one' := by
          ext v x
          simp [rightReg]
        map_mul' := fun g₁ g₂ ↦ by
          ext v x
          simp [rightReg, mul_assoc] }
    refine frobenius_sl2_dim_ge ρ (Submodule.nontrivial_iff_ne_bot.mpr hEne) ?_
    intro v hv
    apply Subtype.ext
    have hconst : ∀ x : SL(2, k), v.1 x = v.1 1 := fun x ↦ by
      have hx := congrArg (fun u : E ↦ u.1 1) (hv x)
      simpa [ρ, rightReg] using hx
    have hsum : ∑ x : SL(2, k), v.1 x = 0 := hEV v.2
    have hcard : (Fintype.card SL(2, k) : ℂ) * v.1 1 = 0 := by
      simpa [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
    have hv1 : v.1 1 = 0 :=
      (mul_eq_zero.mp hcard).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    ext x
    rw [hconst x, hv1]
    rfl
  have hcard' : (Fintype.card SL(2, k) : ℝ) ^ 3 <
      (((Fintype.card k - 1) / 2 : ℕ) : ℝ) *
        A.toFinset.card * B.toFinset.card * C.toFinset.card := by
    simpa [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card'] using h
  have := gowers_triple_product hD hcard'
  simpa using this

end Papers.arxiv_2311_17580
