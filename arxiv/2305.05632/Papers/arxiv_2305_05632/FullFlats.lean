module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_05632.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Quotient Lifting and Forcing Full $k$-Flats in $\mathrm{AG}(n, 2)$

This module formalizes the quotient-lifting machinery, Lemma `seged`, Theorem `order2`, its
accompanying threshold remark, and the resolved $\ell = 0$ case
$\lim_{n \to \infty} \rho(n; k, 2^k) = 1$ of Conjecture 1.11 (`maincon`) in `arXiv:2305.05632v3`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.exists_kFlat_of_quotient_set`,
  `Papers.arxiv_2305_05632.exists_kFlat_of_parallelFlatCount_forcing`:
  lifts a full $(k - \ell)$-flat of $t_0$-point cosets in $\mathbb{F}_2^n / L$ to a
  $[k, t_0 \cdot 2^{k - \ell}]$-flat in $\mathbb{F}_2^n$.
* `Papers.arxiv_2305_05632.exists_popular_diff_two_pow`: popular difference count lower bound
  (Lemma `seged`).
* `Papers.arxiv_2305_05632.order2Const`, `Papers.arxiv_2305_05632.order2_rec`,
  `Papers.arxiv_2305_05632.order2`, `Papers.arxiv_2305_05632.tendsto_order2Const_one`,
  `Papers.arxiv_2305_05632.order2_two_add_delta`: recursive threshold $C_k \le 5/2$, convergence
  $C_k \to 1$, and forcing of full $k$-flats $[k, 2^k]$ (Theorem `order2` and Remark).
* `Papers.arxiv_2305_05632.spectrumDensity_le_one_of_one_le`,
  `Papers.arxiv_2305_05632.forcingSpectrumDensityConjecture_two_pow`:
  upper bound $\rho(n; k, t) \le 1$ for $t \ge 1$ and the resolved $\ell = 0$ case
  $\lim_{n \to \infty} \rho(n; k, 2^k) = 1$ of Conjecture `maincon`.

## Source correspondence

* Lemma 4.2 (`seged`, `main.tex`, lines 531–536):
  `exists_popular_diff_two_pow`.
* Theorem 4.1 (`order2`) and Remark 4.3 (`main.tex`, lines 526–552):
  `order2Const`, `order2_rec`, `order2`, `tendsto_order2Const_one`, `order2_two_add_delta`.
* Resolved $\ell = 0$ case of Conjecture 1.11 (`maincon`, `main.tex`,
  lines 207, 227–229): `forcingSpectrumDensityConjecture_two_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Characteristic-$2$ Vector Space Helpers -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem char2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ x

private theorem char2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_iff_add_eq_zero.mpr (char2_add_self y)).symm]

private theorem char2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [← char2_sub_eq_add, sub_eq_zero]

private theorem mem_cosetFlat_span_singleton {n : ℕ} {v x y : Fin n → ZMod 2} :
    y ∈ cosetFlat (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) x ↔
      y = x ∨ y = x + v := by
  rw [mem_cosetFlat_iff, Submodule.mem_span_singleton, char2_sub_eq_add]
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod2_cases c with rfl | rfl
    · rw [zero_smul] at hc
      exact .inl (char2_add_eq_zero_iff.mp hc.symm)
    · rw [one_smul] at hc
      right
      calc y = (x + x) + y := by rw [char2_add_self, zero_add]
        _ = x + (y + x) := by abel
        _ = x + v := by rw [← hc]
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [zero_smul, char2_add_self]⟩
    · refine ⟨1, ?_⟩
      rw [one_smul]
      calc v = (x + x) + v := by rw [char2_add_self, zero_add]
        _ = (x + v) + x := by abel

/-! ### Reusable Quotient-Lifting Lemma -/

private noncomputable def quotientEquivFin {n ℓ : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (hL : Module.finrank (ZMod 2) L = ℓ) :
    ((Fin n → ZMod 2) ⧸ L) ≃ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2) :=
  LinearEquiv.ofFinrankEq _ _ (by
    have hq := Submodule.finrank_quotient_add_finrank L
    rw [Module.finrank_fin_fun, hL] at hq
    rw [Module.finrank_fin_fun]
    omega)

private noncomputable def quotientCosetSet {n ℓ : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (e : ((Fin n → ZMod 2) ⧸ L) ≃ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2))
    (t₀ : ℕ) (S : Finset (Fin n → ZMod 2)) : Finset (Fin (n - ℓ) → ZMod 2) := by
  classical
  exact Finset.univ.filter fun y ↦
    ∃ x : Fin n → ZMod 2, e (Submodule.Quotient.mk x) = y ∧
      (flatInter S (cosetFlat L x)).card = t₀

private theorem card_quotientCosetSet_eq {n ℓ : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2))
    (e : ((Fin n → ZMod 2) ⧸ L) ≃ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2))
    (t₀ : ℕ) (S : Finset (Fin n → ZMod 2)) :
    (quotientCosetSet L e t₀ S).card = parallelFlatCount L t₀ S := by
  classical
  rw [parallelFlatCount_def]
  unfold quotientCosetSet
  refine Finset.card_bij (fun y hy ↦ cosetFlat L (Finset.mem_filter.mp hy).2.choose)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun H hH ↦ ?_)
  · have hspec := (Finset.mem_filter.mp hy).2.choose_spec
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFlat_ne_bot L _, cosetFlat_direction L _,
      hspec.2⟩
  · have h₁ := (Finset.mem_filter.mp hy₁).2.choose_spec.1
    have h₂ := (Finset.mem_filter.mp hy₂).2.choose_spec.1
    have hq : (Submodule.Quotient.mk (Finset.mem_filter.mp hy₁).2.choose :
        (Fin n → ZMod 2) ⧸ L) =
        Submodule.Quotient.mk (Finset.mem_filter.mp hy₂).2.choose :=
      (Submodule.Quotient.eq L).mpr (cosetFlat_eq_iff.mp heq)
    rw [← h₁, ← h₂, hq]
  · rw [Finset.mem_filter] at hH
    obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot H).mpr hH.2.1
    have hHx : H = cosetFlat L x := by rw [← hH.2.2.1, cosetFlat_direction_eq hx]
    let y : Fin (n - ℓ) → ZMod 2 := e (Submodule.Quotient.mk x)
    have hy : y ∈ Finset.univ.filter (fun y' ↦
        ∃ x' : Fin n → ZMod 2, e (Submodule.Quotient.mk x') = y' ∧
          (flatInter S (cosetFlat L x')).card = t₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl, hHx ▸ hH.2.2.2⟩
    refine ⟨y, hy, ?_⟩
    have hq : (Submodule.Quotient.mk (Finset.mem_filter.mp hy).2.choose :
        (Fin n → ZMod 2) ⧸ L) = Submodule.Quotient.mk x :=
      e.injective (Finset.mem_filter.mp hy).2.choose_spec.1
    rw [hHx, cosetFlat_eq_iff]
    exact (Submodule.Quotient.eq L).mp hq

/-- Lifting a full $(k - \ell)$-flat in $\mathbb{F}_2^{n - \ell} \cong \mathbb{F}_2^n / L$ whose
points represent $L$-cosets meeting $S$ in $t_0$ points produces a $[k, t_0 2^{k - \ell}]$-flat in
$\mathbb{F}_2^n$. -/
theorem exists_kFlat_of_quotient_set {n k ℓ t₀ : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (hL : Module.finrank (ZMod 2) L = ℓ)
    (hℓk : ℓ ≤ k)
    (e : ((Fin n → ZMod 2) ⧸ L) ≃ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) (S' : Finset (Fin (n - ℓ) → ZMod 2))
    (hcoset : ∀ x : Fin n → ZMod 2, e (Submodule.Quotient.mk x) ∈ S' →
      (flatInter S (cosetFlat L x)).card = t₀)
    (H' : AffineSubspace (ZMod 2) (Fin (n - ℓ) → ZMod 2))
    (hH' : IsKFlat (ZMod 2) (k - ℓ) H')
    (hfull : (flatInter S' H').card = 2 ^ (k - ℓ)) :
    ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) k H ∧ (flatInter S H).card = t₀ * 2 ^ (k - ℓ) := by
  classical
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - ℓ) → ZMod 2) := e.toLinearMap.comp L.mkQ
  have hπ_surj : Function.Surjective π := e.surjective.comp (Submodule.Quotient.mk_surjective L)
  have hπ_ker : LinearMap.ker π = L := by
    ext x
    simp only [π, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := H'.comap π.toAffineMap
  have hH_ne : H ≠ ⊥ := by
    obtain ⟨y, hy⟩ := hH'.nonempty
    obtain ⟨x, rfl⟩ := hπ_surj y
    exact (AffineSubspace.nonempty_iff_ne_bot H).mp ⟨x, hy⟩
  have hH_dir : H.direction = H'.direction.comap π := by
    simpa [H, LinearMap.toAffineMap_linear] using
      AffineSubspace.direction_comap (f := π.toAffineMap) (s := H') hH_ne
  have hH_finrank : Module.finrank (ZMod 2) H.direction = k := by
    let φ : H.direction →ₗ[ZMod 2] H'.direction :=
      (π.domRestrict H.direction).codRestrict H'.direction fun v ↦ by
        have hv : v.1 ∈ H'.direction.comap π := by rw [← hH_dir]; exact v.2
        exact hv
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := hπ_surj w
      have hv : v ∈ H.direction := by rw [hH_dir]; exact hw
      exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩
    have hL_le : L ≤ H.direction := by
      rw [hH_dir]
      intro v hv
      change π v ∈ H'.direction
      have h0 : π v = 0 := by rw [← LinearMap.mem_ker, hπ_ker]; exact hv
      rw [h0]
      exact Submodule.zero_mem _
    have hker_eq : Module.finrank (ZMod 2) (LinearMap.ker φ) = ℓ := by
      let ψ : LinearMap.ker φ ≃ₗ[ZMod 2] L :=
        { toFun := fun v ↦ ⟨v.1.1, by
            rw [← hπ_ker, LinearMap.mem_ker]
            exact congrArg Subtype.val (LinearMap.mem_ker.mp v.2)⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun v ↦ ⟨⟨v.1, hL_le v.2⟩, by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change π v.1 = 0
            rw [← LinearMap.mem_ker, hπ_ker]
            exact v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [ψ.finrank_eq, hL]
    have hnull := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, hH'.finrank_direction, hker_eq] at hnull
    omega
  have hH_kflat : IsKFlat (ZMod 2) k H := isKFlat_iff.mpr ⟨hH_ne, hH_finrank⟩
  have hH'_sub : ∀ y ∈ H', y ∈ S' := by
    have huniv : (flatInter Finset.univ H').card = 2 ^ (k - ℓ) := by
      simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hH'
    have heq : flatInter S' H' = flatInter Finset.univ H' :=
      Finset.eq_of_subset_of_card_le (flatInter_mono (Finset.subset_univ S') H')
        (by rw [hfull, huniv])
    intro y hy
    have hmem : y ∈ flatInter Finset.univ H' := mem_flatInter.mpr ⟨Finset.mem_univ y, hy⟩
    exact (mem_flatInter.mp (heq.symm ▸ hmem)).1
  have hcard : (flatInter S H).card = t₀ * 2 ^ (k - ℓ) := by
    have hmaps : ∀ x ∈ flatInter S H, π x ∈ flatInter S' H' := by
      intro x hx
      rw [mem_flatInter] at hx ⊢
      exact ⟨hH'_sub (π x) hx.2, hx.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ y ∈ flatInter S' H',
        ((flatInter S H).filter (fun x ↦ π x = y)).card = t₀ := by
      intro y hy
      rw [mem_flatInter] at hy
      obtain ⟨x₀, hx₀⟩ := hπ_surj y
      have heq_set : (flatInter S H).filter (fun x ↦ π x = y) = flatInter S (cosetFlat L x₀) := by
        ext x
        simp only [Finset.mem_filter, mem_flatInter, mem_cosetFlat_iff]
        constructor
        · rintro ⟨⟨hxS, _⟩, hπx⟩
          refine ⟨hxS, ?_⟩
          rw [← hπ_ker, LinearMap.mem_ker, map_sub, hπx, hx₀, sub_self]
        · rintro ⟨hxS, hsub⟩
          have hπx : π x = y := by
            have h0 : π (x - x₀) = 0 := by rw [← LinearMap.mem_ker, hπ_ker]; exact hsub
            rw [map_sub, sub_eq_zero] at h0
            exact h0.trans hx₀
          exact ⟨⟨hxS, show π x ∈ H' from hπx ▸ hy.2⟩, hπx⟩
      rw [heq_set]
      exact hcoset x₀ (hx₀.symm ▸ hy.1)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hfull, mul_comm]
  exact ⟨H, hH_kflat, hcard⟩

/-- Lifting a forcing condition on `parallelFlatCount L t₀ S` to a
$[k, t_0 \cdot 2^{k - \ell}]$-flat in $\mathbb{F}_2^n$. -/
theorem exists_kFlat_of_parallelFlatCount_forcing {n k ℓ t₀ : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (hL : Module.finrank (ZMod 2) L = ℓ)
    (hℓk : ℓ ≤ k) (S : Finset (Fin n → ZMod 2))
    (hforce : IsForcing (ZMod 2) (n - ℓ) (parallelFlatCount L t₀ S) (k - ℓ) (2 ^ (k - ℓ))) :
    ∃ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      IsKFlat (ZMod 2) k H ∧ (flatInter S H).card = t₀ * 2 ^ (k - ℓ) := by
  let e := quotientEquivFin L hL
  let S' := quotientCosetSet L e t₀ S
  obtain ⟨H', hH', hfull⟩ := isForcing_iff.mp hforce S' (card_quotientCosetSet_eq L e t₀ S)
  refine exists_kFlat_of_quotient_set L hL hℓk e S S' (fun x hx ↦ ?_) H' hH' hfull
  classical
  have hx' : ∃ x' : Fin n → ZMod 2, e (Submodule.Quotient.mk x') = e (Submodule.Quotient.mk x) ∧
      (flatInter S (cosetFlat L x')).card = t₀ := by
    unfold S' quotientCosetSet at hx
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨x', hx'eq, hx'card⟩ := hx'
  have hcos : cosetFlat L x' = cosetFlat L x :=
    cosetFlat_eq_iff.mpr ((Submodule.Quotient.eq L).mp (e.injective hx'eq))
  rw [← hcos]
  exact hx'card

/-! ### Popular Differences and Full $k$-Flats (Lemma `seged` and Theorem `order2`) -/

/-- **Lemma `seged`**: If $|S| \ge D \cdot 2^{\alpha n} + 1$ with $1/2 \le \alpha < 1$ and $D > 0$,
then some nonzero difference $v \in \mathbb{F}_2^n \setminus \{0\}$ occurs in at least
$\frac{D^2}{2} \cdot 2^{(2 \alpha - 1) n}$ unordered pairs of $S$. -/
theorem exists_popular_diff_two_pow {n : ℕ} {S : Finset (Fin n → ZMod 2)} {D α : ℝ}
    (hD : 0 < D) (hα1 : (1 / 2 : ℝ) ≤ α) (hα2 : α < 1)
    (hS : D * (2 : ℝ) ^ (α * (n : ℝ)) + 1 ≤ (S.card : ℝ)) :
    ∃ v : Fin n → ZMod 2, v ≠ 0 ∧
      (D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ)) ≤ (diffPairCount S v : ℝ) := by
  have hpos_pow : 0 < (2 : ℝ) ^ (α * (n : ℝ)) := by positivity
  have hScard_ge2 : 2 ≤ S.card := by
    have hgt1 : (1 : ℝ) < (S.card : ℝ) := by nlinarith
    have : 1 < S.card := by exact_mod_cast hgt1
    omega
  have hcard_le : S.card ≤ 2 ^ n := by simpa [ZMod.card] using S.card_le_univ
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; omega
  let U : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
  have hUcard : U.card = 2 ^ n - 1 := by simp [U]
  have h2pow_gt1 : 1 < 2 ^ n := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn1
  have hUpos : 0 < U.card := by omega
  have hUreal_le : (U.card : ℝ) ≤ (2 : ℝ) ^ n := by
    rw [hUcard, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hsum : (∑ v ∈ U, (diffPairCount S v : ℝ)) = (S.card.choose 2 : ℝ) := by
    exact_mod_cast sum_diffPairCount_eq_choose S
  have hchoose_eq : (S.card.choose 2 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) / 2 := by
    have h2 : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]
      rcases Nat.even_or_odd' S.card with ⟨k, hk | hk⟩ <;> rw [hk]
      · have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
        omega
      · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by simp; ring
        omega
    have h2R : (2 : ℝ) * (S.card.choose 2 : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have hcast : ((2 * S.card.choose 2 : ℕ) : ℝ) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        at hcast
      exact hcast
    linarith
  have hchoose_ge : (D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ)) * (2 : ℝ) ^ n ≤
      (S.card.choose 2 : ℝ) := by
    have hpow_mul : (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ)) * (2 : ℝ) ^ n =
        ((2 : ℝ) ^ (α * (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by positivity : (0 : ℝ) < 2),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    rw [mul_assoc, hpow_mul, hchoose_eq]
    have h1 : D * (2 : ℝ) ^ (α * (n : ℝ)) ≤ (S.card : ℝ) - 1 := by linarith
    have h2 : D * (2 : ℝ) ^ (α * (n : ℝ)) ≤ (S.card : ℝ) := by linarith
    have hprod : (D * (2 : ℝ) ^ (α * (n : ℝ))) ^ 2 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      nlinarith [mul_pos hD hpos_pow]
    nlinarith
  have hsum_ge : (U.card : ℝ) * ((D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ))) ≤
      ∑ v ∈ U, (diffPairCount S v : ℝ) := by
    rw [hsum]
    calc (U.card : ℝ) * ((D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ)))
        ≤ (2 : ℝ) ^ n * ((D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hUreal_le (by positivity)
      _ = (D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ)) * (2 : ℝ) ^ n := mul_comm _ _
      _ ≤ (S.card.choose 2 : ℝ) := hchoose_ge
  by_contra hall
  push Not at hall
  have hlt : ∑ v ∈ U, (diffPairCount S v : ℝ) <
      ∑ _v ∈ U, ((D ^ 2 / 2) * (2 : ℝ) ^ ((2 * α - 1) * (n : ℝ))) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hUpos) fun v hv ↦
      hall v (Finset.ne_of_mem_erase hv)
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

/-- Recursive leading constant $C_k$ in the proof of Theorem `order2`:
$C_1 = 2$ and $C_{k + 1} = \sqrt{C_k} \cdot 2^{1 / 2^k} + 2^{-(k + 1)(1 - 1 / 2^k)}$ for $k \ge 1$.
For $k = 0$ the unused value defaults to $2$. -/
noncomputable def order2Const : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | k + 2 =>
      Real.sqrt (order2Const (k + 1)) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) +
        (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1))))

/-- Base value $C_1 = 2$. -/
@[simp]
theorem order2Const_one : order2Const 1 = 2 := by
  unfold order2Const; rfl

/-- Recurrence equation for `order2Const (k + 2)`. -/
theorem order2Const_succ_succ (k : ℕ) :
    order2Const (k + 2) =
      Real.sqrt (order2Const (k + 1)) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) +
        (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1)))) := by
  conv_lhs => unfold order2Const

/-- Explicit value $C_2 = 5/2$. -/
theorem order2Const_two : order2Const 2 = 5 / 2 := by
  rw [order2Const_succ_succ 0, order2Const_one]
  have h1 : Real.sqrt 2 * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (0 + 1)) = 2 := by
    rw [zero_add, pow_one, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    norm_num
  have h2 : (2 : ℝ) ^ (-(((0 + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (0 + 1)))) = 1 / 2 := by
    have hexp : -(((0 + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (0 + 1))) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]; norm_num
  rw [h1, h2]; norm_num

/-- Positivity: $1 \le C_k$ for all $k \ge 1$. -/
theorem one_le_order2Const : ∀ {k : ℕ}, 1 ≤ k → 1 ≤ order2Const k
  | 0, hk => by omega
  | 1, _ => by rw [order2Const_one]; norm_num
  | k + 2, _ => by
      rw [order2Const_succ_succ]
      have hsqrt : 1 ≤ Real.sqrt (order2Const (k + 1)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_order2Const (by omega))
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hpow2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1)))) := by
        positivity
      nlinarith

/-- Positivity of `order2Const k` for all $k$. -/
theorem order2Const_pos (k : ℕ) : 0 < order2Const k := by
  cases k with
  | zero => unfold order2Const; positivity
  | succ m => linarith [one_le_order2Const (Nat.succ_pos m)]

private theorem sqrt_five_halves_mul_rpow_quarter_lt :
    Real.sqrt (5 / 2) * (2 : ℝ) ^ ((1 / 4 : ℝ)) < 19 / 10 := by
  have h4 : (Real.sqrt (5 / 2) * (2 : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 < (19 / 10 : ℝ) ^ 4 := by
    have hpow : (Real.sqrt (5 / 2) * (2 : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 = (25 / 2 : ℝ) := by
      rw [mul_pow]
      have h1 : (Real.sqrt (5 / 2)) ^ 4 = (25 / 4 : ℝ) := by
        calc (Real.sqrt (5 / 2)) ^ 4 = ((Real.sqrt (5 / 2)) ^ 2) ^ 2 := by ring
          _ = (5 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = 25 / 4 := by norm_num
      have h2 : ((2 : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 = 2 := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h1, h2]; norm_num
    rw [hpow]; norm_num
  by_contra hge
  push Not at hge
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 10) hge 4]

/-- Uniform upper bound $C_k \le 5/2$ for all $k \ge 1$. -/
theorem order2Const_le_five_halves : ∀ {k : ℕ}, 1 ≤ k → order2Const k ≤ 5 / 2
  | 0, hk => by omega
  | 1, _ => by rw [order2Const_one]; norm_num
  | 2, _ => by rw [order2Const_two]
  | k + 3, _ => by
      rw [order2Const_succ_succ (k + 1)]
      have hsqrt_le : Real.sqrt (order2Const (k + 2)) ≤ Real.sqrt (5 / 2) :=
        Real.sqrt_le_sqrt (order2Const_le_five_halves (by omega))
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hinv : 1 / (2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) h4
      have hpow_le : (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 2)) ≤ (2 : ℝ) ^ ((1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv
      have hfirst : Real.sqrt (order2Const (k + 2)) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 2)) <
          19 / 10 :=
        (mul_le_mul hsqrt_le hpow_le (by positivity) (by positivity)).trans_lt
          sqrt_five_halves_mul_rpow_quarter_lt
      have hsecond : (2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 2)))) ≤ 1 / 2 := by
        have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ k + 3 by omega)
        calc (2 : ℝ) ^ (-(((k + 3 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 2))))
            ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      linarith

private theorem isForcing_full_step {n m k : ℕ} {D C : ℝ} (hk : 2 ≤ k)
    (hD : 0 < D) (hm : D * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) + 1 ≤ (m : ℝ))
    (hC : C * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤
      (D ^ 2 / 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))))
    (hrec : ∀ m' : ℕ,
      C * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤ (m' : ℝ) →
      IsForcing (ZMod 2) (n - 1) m' (k - 1) (2 ^ (k - 1))) :
    IsForcing (ZMod 2) n m k (2 ^ k) := by
  rw [isForcing_iff]
  intro S hScard
  let α : ℝ := 1 - 1 / (2 : ℝ) ^ (k - 1)
  have h2k1 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hα1 : (1 / 2 : ℝ) ≤ α := by
    dsimp [α]
    have hinv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) h2k1
    linarith
  have hα2 : α < 1 := by
    dsimp [α]
    linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) by positivity]
  have hS : D * (2 : ℝ) ^ (α * (n : ℝ)) + 1 ≤ (S.card : ℝ) := by
    rw [hScard, mul_comm α (n : ℝ)]; exact hm
  obtain ⟨v, hv, hdiff⟩ := exists_popular_diff_two_pow hD hα1 hα2 hS
  have hexp_eq : (2 * α - 1) * (n : ℝ) = (n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2)) := by
    dsimp [α]
    have hpow : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    rw [hpow]; field_simp; ring
  rw [hexp_eq] at hdiff
  let L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {v}
  have hforce : IsForcing (ZMod 2) (n - 1) (parallelFlatCount L 2 S) (k - 1) (2 ^ (k - 1)) :=
    hrec (parallelFlatCount L 2 S)
      (by rw [parallelFlatCount_span_two_eq S hv]; exact hC.trans hdiff)
  obtain ⟨H, hH, hcard⟩ :=
    exists_kFlat_of_parallelFlatCount_forcing L (finrank_span_singleton hv) (by omega) S hforce
  refine ⟨H, hH, ?_⟩
  rw [hcard]
  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

/-- Recursive form of Theorem `order2`: for all $1 \le k \le n$,
$|S| \ge C_k \cdot 2^{n (1 - 1 / 2^{k - 1})}$ forces a $[k, 2^k]$-flat. -/
theorem order2_rec : ∀ {k n m : ℕ}, 1 ≤ k → k ≤ n →
    order2Const k * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) ≤ (m : ℝ) →
    IsForcing (ZMod 2) n m k (2 ^ k)
  | 0, _, _, hk, _, _ => by omega
  | 1, n, m, _, _, hm => by
      rw [isForcing_iff]
      intro S hScard
      rw [order2Const_one] at hm
      have hm2 : 2 ≤ m := by
        have : (2 : ℝ) ≤ (m : ℝ) := by simpa using hm
        exact_mod_cast this
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let v : Fin n → ZMod 2 := x + y
      have hv : v ≠ 0 := fun h0 ↦ hxy (char2_add_eq_zero_iff.mp h0)
      let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) {v}
      refine ⟨cosetFlat W x, isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv), ?_⟩
      have hinter : flatInter S (cosetFlat W x) = {x, y} := by
        ext z
        simp only [W, mem_flatInter, mem_cosetFlat_span_singleton, Finset.mem_insert,
          Finset.mem_singleton]
        have hxv : x + v = y := by dsimp [v]; rw [← add_assoc, char2_add_self, zero_add]
        rw [hxv]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨by rcases hz with rfl | rfl <;> assumption, hz⟩⟩
      rw [hinter, Finset.card_pair hxy, pow_one]
  | k + 2, n, m, _, hkn, hm => by
      let D : ℝ := Real.sqrt (order2Const (k + 1)) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1))
      have hDpos : 0 < D := mul_pos (Real.sqrt_pos.mpr (order2Const_pos (k + 1))) (by positivity)
      have hm_step : D * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1))) + 1 ≤ (m : ℝ) := by
        rw [show k + 2 - 1 = k + 1 by rfl, order2Const_succ_succ k, add_mul] at hm
        have htail_ge : (1 : ℝ) ≤
            (2 : ℝ) ^ (-(((k + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1)))) *
              (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k + 1))) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
          refine Real.one_le_rpow (by norm_num) ?_
          have hknR : ((k + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          have hinv : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          nlinarith
        dsimp [D]; linarith
      have hC_eq : order2Const (k + 1) *
          (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ k)) =
          (D ^ 2 / 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ k)) := by
        have hDsq : D ^ 2 = order2Const (k + 1) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ k) := by
          dsimp [D]
          rw [mul_pow, Real.sq_sqrt (order2Const_pos (k + 1)).le,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
          congr 2
          rw [pow_succ', Nat.cast_ofNat]
          field_simp
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hexp_eq : ((n : ℝ) - 1) * (1 - 1 / (2 : ℝ) ^ k) =
            (1 / (2 : ℝ) ^ k + (-1 : ℝ)) + (n : ℝ) * (1 - 1 / (2 : ℝ) ^ k) := by ring
        calc order2Const (k + 1) * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ k))
            = order2Const (k + 1) * ((2 : ℝ) ^ (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (-1 : ℝ) *
                (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ k))) := by
              rw [hn1, hexp_eq, Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
          _ = (D ^ 2 / 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ k)) := by
              rw [hDsq, Real.rpow_neg_one]; ring
      exact isForcing_full_step (by omega) hDpos hm_step hC_eq.le
        (fun m' hm' ↦ order2_rec (k := k + 1) (n := n - 1) (by omega) (by omega) hm')

/-- **Theorem `order2`**: For all integers $1 \le k \le n$ and $m \ge \frac{5}{2} \cdot
2^{n (1 - 1 / 2^{k - 1})}$, we have $[n, m]_2 \to [k, 2^k]$. -/
theorem order2 {n k m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : (5 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) ≤ (m : ℝ)) :
    IsForcing (ZMod 2) n m k (2 ^ k) :=
  order2_rec hk hkn
    ((mul_le_mul_of_nonneg_right (order2Const_le_five_halves hk) (by positivity)).trans hm)

/-- **Remark after Theorem `order2` (part 1)**: The recursive constants satisfy
$\lim_{k \to \infty} C_k = 1$. -/
theorem tendsto_order2Const_one :
    Filter.Tendsto order2Const Filter.atTop (nhds 1) := by
  have hlin_le_pow : ∀ m : ℕ, 4 * m + 1 ≤ 2 * 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        have h2 : 2 ≤ 2 ^ (m + 1) :=
          (Nat.pow_le_pow_right (by omega) (by omega) : 2 ^ 1 ≤ 2 ^ (m + 1))
        rw [pow_succ']
        omega
  have haux : ∀ m : ℕ, order2Const (m + 1) ≤ 1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => rw [zero_add, order2Const_one]; norm_num
    | succ m ih =>
        rw [order2Const_succ_succ m]
        have hpow_succ : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
        have h1 : Real.sqrt (order2Const (m + 1)) ≤ 1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hsq : (1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) ^ 2 =
              1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ m +
                ((4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) ^ 2 := by
            rw [hpow_succ]; field_simp; ring
          linarith [sq_nonneg ((4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1))]
        have h2 : (2 : ℝ) ^ (1 / (2 : ℝ) ^ (m + 1)) ≤ 1 + 1 / (2 : ℝ) ^ (m + 1) := by
          have hpow_eq : ((2 : ℝ) ^ (1 / (2 : ℝ) ^ (m + 1))) ^ (2 ^ (m + 1)) = 2 := by
            rw [← Real.rpow_natCast _ (2 ^ (m + 1)), ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
            push_cast
            rw [one_div_mul_cancel (by positivity), Real.rpow_one]
          have hbern : (2 : ℝ) ≤ (1 + 1 / (2 : ℝ) ^ (m + 1)) ^ (2 ^ (m + 1)) := by
            have hge : (-2 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by
              linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) by positivity]
            have h := one_add_mul_le_pow hge (2 ^ (m + 1))
            push_cast at h
            rw [mul_one_div_cancel (by positivity)] at h
            linarith
          by_contra hgt
          push Not at hgt
          have hlt : (1 + 1 / (2 : ℝ) ^ (m + 1)) ^ (2 ^ (m + 1)) <
              ((2 : ℝ) ^ (1 / (2 : ℝ) ^ (m + 1))) ^ (2 ^ (m + 1)) :=
            pow_lt_pow_left₀ hgt (by positivity) (by positivity)
          linarith
        have h3 : (2 : ℝ) ^ (-(((m + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (m + 1)))) ≤
            1 / (2 : ℝ) ^ (m + 1) := by
          have hexp : -(((m + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (m + 1))) ≤
              -(((m + 1 : ℕ) : ℝ)) := by
            have hlin_pow : ∀ k : ℕ, k + 2 ≤ 2 ^ (k + 1) := by
              intro k
              induction k with
              | zero => norm_num
              | succ j ihj =>
                  have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
                  calc (j + 1) + 2 = (j + 2) + 1 := by omega
                    _ ≤ 2 ^ (j + 1) + 2 ^ (j + 1) := Nat.add_le_add ihj h1
                    _ = 2 ^ (j + 1 + 1) := by rw [pow_succ']; ring
            have hdiv_le : ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact_mod_cast hlin_pow m
            have halg : ((m + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (m + 1)) =
                ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by ring
            rw [halg]
            push_cast at hdiv_le ⊢
            linarith
          calc (2 : ℝ) ^ (-(((m + 2 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (m + 1))))
              ≤ (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ))) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = 1 / (2 : ℝ) ^ (m + 1) := by
                rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
        have hprod : Real.sqrt (order2Const (m + 1)) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (m + 1)) ≤
            (1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) * (1 + 1 / (2 : ℝ) ^ (m + 1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hfrac_le : (4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hcast : ((4 * m + 1 : ℕ) : ℝ) ≤ ((2 * 2 ^ (m + 1) : ℕ) : ℝ) := by
            exact_mod_cast hlin_le_pow m
          push_cast at hcast; linarith
        have hmul_le : ((4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ (m + 1)) ≤
            2 * (1 / (2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_right hfrac_le (by positivity)
        have halg : (1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) * (1 + 1 / (2 : ℝ) ^ (m + 1)) +
            1 / (2 : ℝ) ^ (m + 1) =
            1 + (4 * (m : ℝ) + 3) / (2 : ℝ) ^ (m + 1) +
              ((4 * (m : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) * (1 / (2 : ℝ) ^ (m + 1)) := by ring
        have htarget : 1 + (4 * ((m + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (m + 1) =
            1 + (4 * (m : ℝ) + 3) / (2 : ℝ) ^ (m + 1) + 2 * (1 / (2 : ℝ) ^ (m + 1)) := by
          push_cast; ring
        linarith
  have hshift : Filter.Tendsto (fun m : ℕ ↦ order2Const (m + 1)) Filter.atTop (nhds 1) := by
    have hupper : Filter.Tendsto (fun m : ℕ ↦ 1 + (4 * (m : ℝ) + 1) / (2 : ℝ) ^ m)
        Filter.atTop (nhds 1) := by
      have h32 : ∀ m : ℕ, 4 * (m : ℝ) + 1 ≤ 5 * (3 / 2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
            rw [pow_succ]; push_cast
            by_cases hm0 : m = 0
            · subst hm0; norm_num
            · by_cases hm1 : m = 1
              · subst hm1; norm_num
              · have hge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
                  calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
                    _ ≤ (3 / 2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
                nlinarith
      have hterm : Filter.Tendsto (fun m : ℕ ↦ (4 * (m : ℝ) + 1) / (2 : ℝ) ^ m)
          Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
            (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
              (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (5 : ℝ))
        calc (4 * (m : ℝ) + 1) / (2 : ℝ) ^ m
            ≤ (5 * (3 / 2 : ℝ) ^ m) / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_right (h32 m) (by positivity)
          _ = 5 * (3 / 4 : ℝ) ^ m := by rw [mul_div_assoc, ← div_pow]; norm_num
      simpa using tendsto_const_nhds.add hterm
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m ↦ one_le_order2Const (Nat.succ_pos m)) haux
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- **Remark after Theorem `order2` (part 2)**: For each fixed $k \ge 1$ and $\delta > 0$,
$|S| \ge (2 + \delta) \cdot 2^{n (1 - 1 / 2^{k - 1})}$ forces a $[k, 2^k]$-flat for all
sufficiently large $n$. -/
theorem order2_two_add_delta {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {n m : ℕ}, N ≤ n →
      (2 + δ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) ≤ (m : ℝ) →
      IsForcing (ZMod 2) n m k (2 ^ k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, fun {n m} hn hm ↦ order2_rec (by omega) hn ?_⟩
    rw [order2Const_one]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (1 - 1))) by positivity]
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1)))))
        Filter.atTop (nhds 0) := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hinv : 1 / (2 : ℝ) ^ (k - 1) ≤ 1 / 2 := by
        rw [one_div, one_div]; exact inv_anti₀ (by norm_num) h2
      have hr : (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ) ^ (k - 1))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).congr fun n ↦ ?_
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1; ring
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
    refine ⟨max k N₀, fun {n m} hn hm ↦ ?_⟩
    have hdist := hN₀ n ((le_max_right k N₀).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
    have hone_le : (1 : ℝ) ≤ δ * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) := by
      have hmul := mul_le_mul_of_nonneg_right hdist.le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))))
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hm_plus : (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1))) + 1 ≤ (m : ℝ) := by
      linarith
    let C : ℝ := order2Const (k - 1)
    have hC_bound : C * (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) ≤
        ((2 : ℝ) ^ 2 / 2) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) := by
      have hfactor : C * (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ) ^ (k - 2))) ≤ 2 := by
        rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
        · dsimp [C]; norm_num
        · have hC52 : C ≤ 5 / 2 := order2Const_le_five_halves (by omega)
          have h2k2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hinv : 1 / (2 : ℝ) ^ (k - 2) ≤ 1 / 2 := by
            rw [one_div, one_div]; exact inv_anti₀ (by norm_num) h2k2
          have hpow_le : (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ) ^ (k - 2))) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hprod_lt : (5 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 2 := by
            have hsq : ((5 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 < 2 ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) 2,
                ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
              have hexp : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by push_cast; ring
              rw [hexp, Real.rpow_neg_one]; norm_num
            nlinarith [show (0 : ℝ) ≤ (5 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]
          exact (mul_le_mul hC52 hpow_le (by positivity) (by positivity)).trans hprod_lt.le
      have hsplit : (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) =
          (2 : ℝ) ^ (-(1 - 1 / (2 : ℝ) ^ (k - 2))) *
            (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 2))) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsplit, ← mul_assoc, show ((2 : ℝ) ^ 2 / 2) = 2 by norm_num]
      exact mul_le_mul_of_nonneg_right hfactor (by positivity)
    exact isForcing_full_step hk2 (by norm_num) hm_plus hC_bound
      (fun m' hm' ↦ order2_rec (k := k - 1) (n := n - 1) (by omega) (by omega) (by
        rwa [show k - 1 - 1 = k - 2 by omega]))

/-! ### Resolved $\ell = 0$ Case of Conjecture `maincon` -/

/-- For $t \ge 1$, the empty set has intersection size $0 \ne t$, so
$\mathrm{Sp}(n; k, t) \subseteq [1, 2^n]$ and $\rho(n; k, t) \le 1$. -/
theorem spectrumDensity_le_one_of_one_le {n k t : ℕ} (ht : 1 ≤ t) :
    spectrumDensity (ZMod 2) n k t ≤ 1 := by
  rw [spectrumDensity_def, ZMod.card, Nat.cast_ofNat,
    div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have hsub : forcingSpectrum (ZMod 2) n k t ⊆ Finset.Icc 1 (2 ^ n) := by
    intro m hm
    rw [mem_forcingSpectrum_iff, ZMod.card] at hm
    rw [Finset.mem_Icc]
    refine ⟨?_, hm.1⟩
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨H, _, hcard⟩ := isForcing_iff.mp hm.2 ∅ rfl
    simp at hcard
    omega
  have hcard : (forcingSpectrum (ZMod 2) n k t).card ≤ 2 ^ n := by
    calc (forcingSpectrum (ZMod 2) n k t).card
        ≤ (Finset.Icc 1 (2 ^ n)).card := Finset.card_le_card hsub
      _ = 2 ^ n := by simp
  exact_mod_cast hcard

/-- **Resolved $\ell = 0$ case of Conjecture 1.11 (`maincon`, `main.tex`, lines 207, 227–229)**:
for every $k \ge 1$, $\lim_{n \to \infty} \rho(n; k, 2^k) = 1$. -/
theorem forcingSpectrumDensityConjecture_two_pow {k : ℕ} (hk : 1 ≤ k) :
    forcingSpectrumDensityConjecture k (2 ^ k) := by
  rw [forcingSpectrumDensityConjecture_iff, Metric.tendsto_atTop]
  intro ε hε
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (5 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - 1))) +
        (1 : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - 1))))
        Filter.atTop (nhds 0) := by
      have hr : (2 : ℝ) ^ (-(1 / (2 : ℝ) ^ (k - 1))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (k - 1) by positivity])
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).congr fun n ↦ ?_
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (h1.const_mul (5 / 2 : ℝ)).add h2
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
  refine ⟨max k N₀, fun n hn ↦ ?_⟩
  have hkn : k ≤ n := (le_max_left k N₀).trans hn
  have hdist := hN₀ n ((le_max_right k N₀).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let L : ℝ := (5 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (1 - 1 / (2 : ℝ) ^ (k - 1)))
  have hL_eq : L = (5 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - 1))) * (2 : ℝ) ^ n := by
    dsimp [L]
    rw [mul_assoc, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    congr 2; ring
  have hL_le_half : L ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
    have h1 : (5 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - 1))) ≤ 1 / 2 := by
      have : 0 < (1 : ℝ) / (2 : ℝ) ^ n := by positivity
      linarith
    rw [hL_eq]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  let a : ℕ := Nat.ceil L
  have ha_le : a ≤ 2 ^ n := by
    have ha_lt : (a : ℝ) < L + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : 2 ≤ 2 ^ n :=
        (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact_mod_cast this
    have : (a : ℝ) ≤ (2 : ℝ) ^ n := by linarith
    exact_mod_cast this
  have hsub : Finset.Icc a (2 ^ n) ⊆ forcingSpectrum (ZMod 2) n k (2 ^ k) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [mem_forcingSpectrum_iff, ZMod.card]
    exact ⟨hm.2, order2 hk hkn ((Nat.le_ceil L).trans (Nat.cast_le.mpr hm.1))⟩
  have hIcc_card : ((Finset.Icc a (2 ^ n)).card : ℝ) = (2 : ℝ) ^ n + 1 - (a : ℝ) := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  have hcard_ge : ((Finset.Icc a (2 ^ n)).card : ℝ) ≤
      ((forcingSpectrum (ZMod 2) n k (2 ^ k)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have ha_lt : (a : ℝ) < L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdens_ge : 1 - δ ≤ spectrumDensity (ZMod 2) n k (2 ^ k) := by
    rw [spectrumDensity_def, ZMod.card, Nat.cast_ofNat,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    have hmul : ((5 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) / (2 : ℝ) ^ (k - 1))) +
        (1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = L + 1 := by
      rw [add_mul, ← hL_eq]; field_simp
    have hlt2 := mul_lt_mul_of_pos_right hdist (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    rw [hmul] at hlt2
    linarith
  have hdens_le : spectrumDensity (ZMod 2) n k (2 ^ k) ≤ 1 :=
    spectrumDensity_le_one_of_one_le h2k_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2305_05632
