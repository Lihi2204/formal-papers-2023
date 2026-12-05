module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.SupportBoxes

/-!
# Bounded UV/IR Cutoff Operators, Cutoff Symmetry, and Telescoping

This module formalizes the bounded UV/IR cutoff creation and annihilation operators
$\hat A^{R+}_{n-1}$ and $\hat A^{R-}_n$, their Hilbert-space adjointness (cutoff symmetry), and
the repaired finite-sector telescoping identity together with a genuine-carrier counterexample to
the `+` sign printed in Section 7 of Mads J. Damgaard, *Self-adjointness of a simplified Dirac
interaction operator without any cutoffs* (`arXiv:2311.12870v1`), proved under standard Lean
axioms.

## Main declarations and source correspondence

* Section 7, Eqs. `\label{cut_off_hat_As}`, `\label{cut_off_symmetry}`, and lines 1609–1642:
  `cutoffAPlusFn`, `cutoffAMinusFn`, `cutoffAPlusLp`, `cutoffAMinusLp`,
  `inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp`, `cutoffInnerLeft`, `cutoffInnerRight`,
  `cutoff_inner_telescoping_sub`, `exists_cutoff_inner_telescoping_add_ne`.

## Formalization notes

* Section 7, lines 1627–1629 and Eq. `\label{limit_of_symmetry_diviation}` (`arXiv:2311.12870v1`):
  the finite-sector telescoping difference $\langle \hat A^R \phi \mid \psi \rangle_N -
  \langle \phi \mid \hat A^R \psi \rangle_N$ is printed with a `+` sign between the two boundary
  terms; the exact identity has a `-` sign (`cutoff_inner_telescoping_sub`), and the `+` formula
  fails for every $R > 1$ and $N \in \mathbb{N}$ (`exists_cutoff_inner_telescoping_add_ne`).
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2311_12870

private abbrev annSet (n : ℕ) (r R : ℝ) : Set (ConfigSpace n) := annulusBox n r R ×ˢ Set.univ

private theorem integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {Φ : α → β}
    (hmp : MeasurePreserving Φ μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    (∫ x : α, g (Φ x) ∂μ) = ∫ y : β, g y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])
  rwa [hmp.map_eq, eq_comm] at h

private theorem memLp_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hfn : (fun x ↦ ∑ i ∈ Finset.cons a t hat, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; rw [Finset.sum_cons, Pi.add_apply]
    exact hfn ▸ (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem lp_coeFn_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} (s : Finset ι) (U : ι → Lp E p μ) :
    ((∑ i ∈ s, U i : Lp E p μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, U i x := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero E p μ
  | cons a t hat ih =>
    rw [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (U a) (∑ i ∈ t, U i), ih] with x hadd ht
    rw [hadd, Pi.add_apply, ht, Finset.sum_cons]

private theorem toLp_eq_of_ae {n : ℕ} {f : ConfigSpace n → ℂ} (hf : MemLp f 2 volume)
    {F : SectorHilbert n} (hF : (F : ConfigSpace n → ℂ) =ᵐ[volume] f) : hf.toLp f = F :=
  Lp.ext ((MemLp.coeFn_toLp hf).trans hF.symm)

private theorem toLp_add_of_ae {n : ℕ} {f g h : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hae : h =ᵐ[volume] fun x ↦ f x + g x) : hh.toLp h = hf.toLp f + hg.toLp g := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hh, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
    MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg, hae] with x h0 h1 h2 h3 h4
  rw [h0, h1, Pi.add_apply, h2, h3, h4]

private theorem toLp_smul_of_ae {n : ℕ} (c : ℂ) {f h : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) (hh : MemLp h 2 volume)
    (hae : h =ᵐ[volume] fun x ↦ c • f x) : hh.toLp h = c • hf.toLp f := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp hh, Lp.coeFn_smul c (hf.toLp f),
    MemLp.coeFn_toLp hf, hae] with x h0 h1 h2 h3
  rw [h0, h1, Pi.smul_apply, h2, h3]

/-- Pointwise UV/IR cutoff creation operator
$\hat A^{(r,R)+}_n f = 1_{(B_{R,3} \setminus B_{r,3})^{n+1} \times \mathbb{R}^3} \hat A^+_n f$. -/
def cutoffAPlusFn (n : ℕ) (r R : ℝ) (f : ConfigSpace n → ℂ) : ConfigSpace (n + 1) → ℂ :=
  (annulusBox (n + 1) r R ×ˢ Set.univ).indicator (aPlusSector n f)

/-- Pointwise UV/IR cutoff annihilation operator
$\hat A^{(r,R)-}_{n+1} g = 1_{(B_{R,3} \setminus B_{r,3})^n \times \mathbb{R}^3}
\hat A^-_{n+1}(1_{(B_{R,3} \setminus B_{r,3})^{n+1} \times \mathbb{R}^3} g)$. -/
def cutoffAMinusFn (n : ℕ) (r R : ℝ) (g : ConfigSpace (n + 1) → ℂ) : ConfigSpace n → ℂ :=
  (annulusBox n r R ×ˢ Set.univ).indicator
    (aMinusSector n ((annulusBox (n + 1) r R ×ˢ Set.univ).indicator g))

theorem cutoffAPlusFn_def (n : ℕ) (r R : ℝ) (f : ConfigSpace n → ℂ) : cutoffAPlusFn n r R f =
    (annulusBox (n + 1) r R ×ˢ Set.univ).indicator (aPlusSector n f) := by rfl

theorem cutoffAMinusFn_def (n : ℕ) (r R : ℝ) (g : ConfigSpace (n + 1) → ℂ) :
    cutoffAMinusFn n r R g = (annulusBox n r R ×ˢ Set.univ).indicator
      (aMinusSector n ((annulusBox (n + 1) r R ×ˢ Set.univ).indicator g)) := by rfl

@[simp] theorem cutoffAPlusFn_apply (n : ℕ) (r R : ℝ) (f : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 1)) : cutoffAPlusFn n r R f x =
      (annulusBox (n + 1) r R ×ˢ Set.univ).indicator (aPlusSector n f) x := by rfl

@[simp] theorem cutoffAMinusFn_apply (n : ℕ) (r R : ℝ) (g : ConfigSpace (n + 1) → ℂ)
    (x : ConfigSpace n) : cutoffAMinusFn n r R g x = (annulusBox n r R ×ˢ Set.univ).indicator
      (aMinusSector n ((annulusBox (n + 1) r R ×ˢ Set.univ).indicator g)) x := by rfl

@[simp] theorem cutoffAPlusFn_zero (n : ℕ) (r R : ℝ) :
    cutoffAPlusFn n r R (0 : ConfigSpace n → ℂ) = 0 := by ext x; simp

@[simp] theorem cutoffAMinusFn_zero (n : ℕ) (r R : ℝ) :
    cutoffAMinusFn n r R (0 : ConfigSpace (n + 1) → ℂ) = 0 := by ext x; simp

theorem insertCoord_mem_annulusBox_iff {n : ℕ} (i : Fin (n + 1)) (r R : ℝ)
    (q : Vec3) (k : PhotonMomenta n) :
    insertCoord i q k ∈ annulusBox (n + 1) r R ↔ q ∈ annulus3 r R ∧ k ∈ annulusBox n r R := by
  simp only [mem_annulusBox_iff, mem_annulus3_iff]
  refine ⟨fun h ↦ ⟨by simpa using h i, fun j ↦ by simpa using h (i.succAbove j)⟩,
    fun ⟨hq, hk⟩ l ↦ ?_⟩
  by_cases hli : l = i
  · subst hli; simpa using hq
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hli; simpa using hk j

private theorem annulus3_subset_ball3_max (r R : ℝ) : annulus3 r R ⊆ ball3 (max R 0) :=
  fun _ hq ↦ (mem_ball3_iff _ _).mpr (((mem_annulus3_iff r R _).mp hq).1.trans_le (le_max_left R 0))

private theorem measurableSet_annulusProd (n : ℕ) (r R : ℝ) : MeasurableSet (annSet n r R) :=
  (measurableSet_annulusBox n r R).prod MeasurableSet.univ

theorem cutoffAPlusFn_congr_ae {n : ℕ} (r R : ℝ) {f g : ConfigSpace n → ℂ}
    (hfg : f =ᵐ[volume] g) : cutoffAPlusFn n r R f =ᵐ[volume] cutoffAPlusFn n r R g :=
  (aPlusSector_congr_ae hfg).indicator

theorem cutoffAMinusFn_congr_ae {n : ℕ} (r R : ℝ) {f g : ConfigSpace (n + 1) → ℂ}
    (hfg : f =ᵐ[volume] g) : cutoffAMinusFn n r R f =ᵐ[volume] cutoffAMinusFn n r R g :=
  (aMinusSector_congr_ae hfg.indicator).indicator

private theorem norm_sq_eq_integral_norm_sq {n : ℕ} (f : SectorHilbert n) :
    ‖f‖ ^ 2 = ∫ x : ConfigSpace n, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

private theorem integral_norm_sq_of_memLp {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : MemLp f 2 volume) : (∫ x : ConfigSpace n, ‖f x‖ ^ 2) = ‖hf.toLp f‖ ^ 2 := by
  rw [norm_sq_eq_integral_norm_sq (hf.toLp f)]
  exact integral_congr_ae ((MemLp.coeFn_toLp hf).mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem memLp_indicator_annulus_aPlusTerm (n : ℕ) (r R : ℝ) (i : Fin (n + 1))
    {f : ConfigSpace n → ℂ} (hf : MemLp f 2 volume) :
    MemLp ((annSet (n + 1) r R).indicator (aPlusTerm n i f)) 2 volume ∧
      (∫ x : ConfigSpace (n + 1), ‖(annSet (n + 1) r R).indicator (aPlusTerm n i f) x‖ ^ 2) ≤
        (n + 1 : ℝ)⁻¹ * (2 * Real.pi * max R 0 ^ 2) * ∫ y : ConfigSpace n, ‖f y‖ ^ 2 := by
  set R₀ := max R 0
  have haesm := (AEStronglyMeasurable.aPlusTerm i hf.aestronglyMeasurable).indicator
    (measurableSet_annulusProd (n + 1) r R)
  have hf_sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hball_int : Integrable ((ball3 R₀).indicator fun q : Vec3 ↦ ‖q‖⁻¹) volume :=
    (integrable_indicator_iff (measurableSet_ball3 R₀)).mpr (integrableOn_inv_norm_ball3 R₀)
  have hprod_int : Integrable (fun yq : ConfigSpace n × Vec3 ↦
      (n + 1 : ℝ)⁻¹ * (‖f yq.1‖ ^ 2 * (ball3 R₀).indicator (fun q ↦ ‖q‖⁻¹) yq.2)) volume := by
    rw [Measure.volume_eq_prod]; exact (hf_sq.mul_prod hball_int).const_mul (n + 1 : ℝ)⁻¹
  have hdom_int :=
    (measurePreserving_removeCoord_add_prod i).integrable_comp_of_integrable hprod_int
  have hpw : ∀ x : ConfigSpace (n + 1),
      ‖(annSet (n + 1) r R).indicator (aPlusTerm n i f) x‖ ^ 2 ≤
        (n + 1 : ℝ)⁻¹ * (‖f (removeCoord i x.1, x.2 + x.1 i)‖ ^ 2 *
          (ball3 R₀).indicator (fun q ↦ ‖q‖⁻¹) (x.1 i)) := fun x ↦ by
    by_cases hx : x ∈ annSet (n + 1) r R
    · have hqi := annulus3_subset_ball3_max r R ((annulusBox_def (n + 1) r R ▸ hx.1) i)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hqi, aPlusTerm_apply, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, mul_inv, mul_pow,
        inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (norm_nonneg _)]
      ring_nf; exact le_rfl
    · rw [Set.indicator_of_notMem hx, norm_zero, sq, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
  have hsq_int : Integrable (fun x ↦ ‖(annSet (n + 1) r R).indicator (aPlusTerm n i f) x‖ ^ 2)
      volume := hdom_int.mono' (haesm.norm.pow 2)
    (Eventually.of_forall fun x ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpw x))
  refine ⟨(memLp_two_iff_integrable_sq_norm haesm).mpr hsq_int, ?_⟩
  calc (∫ x : ConfigSpace (n + 1), ‖(annSet (n + 1) r R).indicator (aPlusTerm n i f) x‖ ^ 2)
      ≤ ∫ x : ConfigSpace (n + 1), (n + 1 : ℝ)⁻¹ * (‖f (removeCoord i x.1, x.2 + x.1 i)‖ ^ 2 *
          (ball3 R₀).indicator (fun q ↦ ‖q‖⁻¹) (x.1 i)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hdom_int
          (Eventually.of_forall hpw)
    _ = ∫ yq : ConfigSpace n × Vec3,
          (n + 1 : ℝ)⁻¹ * (‖f yq.1‖ ^ 2 * (ball3 R₀).indicator (fun q ↦ ‖q‖⁻¹) yq.2) :=
        integral_comp_mp (measurePreserving_removeCoord_add_prod i) hprod_int.aestronglyMeasurable
    _ = (n + 1 : ℝ)⁻¹ * ((∫ y : ConfigSpace n, ‖f y‖ ^ 2) *
          ∫ q : Vec3, (ball3 R₀).indicator (fun q ↦ ‖q‖⁻¹) q) := by
        rw [integral_const_mul, Measure.volume_eq_prod]
        exact congrArg _ (integral_prod_mul (L := ℝ) (fun y : ConfigSpace n ↦ ‖f y‖ ^ 2) _)
    _ = (n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2) * ∫ y : ConfigSpace n, ‖f y‖ ^ 2 := by
        rw [MeasureTheory.integral_indicator (measurableSet_ball3 R₀),
          integral_ball3_inv_norm (le_max_right R 0)]; ring

/-- `cutoffAPlusFn n r R` maps $L^2(\mathrm{ConfigSpace}\, n)$ into
$L^2(\mathrm{ConfigSpace}\, (n + 1))$. -/
theorem memLp_cutoffAPlusFn {n : ℕ} (r R : ℝ) {f : ConfigSpace n → ℂ} (hf : MemLp f 2 volume) :
    MemLp (cutoffAPlusFn n r R f) 2 volume := by
  have hsum : cutoffAPlusFn n r R f = fun x ↦
      ∑ i : Fin (n + 1), (annSet (n + 1) r R).indicator (aPlusTerm n i f) x := by
    ext x; by_cases hx : x ∈ annSet (n + 1) r R <;>
      simp [cutoffAPlusFn_apply, hx, aPlusSector_apply]
  exact hsum ▸ memLp_finset_sum_aux Finset.univ fun i _ ↦
    (memLp_indicator_annulus_aPlusTerm n r R i hf).1

private theorem norm_sum_sector_le_sqrt {d n : ℕ} (U : Fin (n + 1) → SectorHilbert d)
    {R normB : ℝ} (hB : 0 ≤ normB)
    (hU : ∀ i : Fin (n + 1), ‖U i‖ ^ 2 ≤ (n + 1 : ℝ)⁻¹ * (2 * Real.pi * max R 0 ^ 2) * normB ^ 2) :
    ‖∑ i : Fin (n + 1), U i‖ ≤ Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * normB := by
  have hsq : ‖∑ i : Fin (n + 1), U i‖ ^ 2 ≤ (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * normB ^ 2 :=
    calc ‖∑ i : Fin (n + 1), U i‖ ^ 2
        ≤ (Fintype.card (Fin (n + 1)) : ℝ) * ∑ i : Fin (n + 1), ‖U i‖ ^ 2 := by
          simpa using norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ U
      _ ≤ (n + 1 : ℝ) * ∑ _i : Fin (n + 1),
            ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * max R 0 ^ 2) * normB ^ 2) := by
          rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; gcongr with i _; exact hU i
      _ = (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * normB ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hB)]
  exact Real.sqrt_le_sqrt (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]))

private def cutoffPlusTermLp (n : ℕ) (r R : ℝ) (i : Fin (n + 1)) (f : SectorHilbert n) :
    SectorHilbert (n + 1) :=
  (memLp_indicator_annulus_aPlusTerm n r R i (Lp.memLp f)).1.toLp
    ((annSet (n + 1) r R).indicator (aPlusTerm n i f))

private theorem toLp_cutoffAPlusFn_eq_sum {n : ℕ} (r R : ℝ) (f : SectorHilbert n) :
    (memLp_cutoffAPlusFn r R (Lp.memLp f)).toLp (cutoffAPlusFn n r R f) =
      ∑ i : Fin (n + 1), cutoffPlusTermLp n r R i f := by
  apply toLp_eq_of_ae
  filter_upwards [lp_coeFn_finset_sum_aux Finset.univ (fun i ↦ cutoffPlusTermLp n r R i f),
    eventually_all.mpr fun i ↦
      MemLp.coeFn_toLp (memLp_indicator_annulus_aPlusTerm n r R i (Lp.memLp f)).1] with x hSum hUi
  rw [hSum]; dsimp only [cutoffPlusTermLp]; rw [Finset.sum_congr rfl fun i _ ↦ hUi i]
  by_cases hx : x ∈ annSet (n + 1) r R <;> simp [cutoffAPlusFn_apply, hx, aPlusSector_apply]

private theorem norm_cutoffAPlusFn_toLp_le {n : ℕ} (r R : ℝ) (f : SectorHilbert n) :
    ‖(memLp_cutoffAPlusFn r R (Lp.memLp f)).toLp (cutoffAPlusFn n r R f)‖ ≤
      Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * ‖f‖ := by
  rw [toLp_cutoffAPlusFn_eq_sum]; refine norm_sum_sector_le_sqrt _ (norm_nonneg f) fun i ↦ ?_
  rw [cutoffPlusTermLp, ← integral_norm_sq_of_memLp
    (memLp_indicator_annulus_aPlusTerm n r R i (Lp.memLp f)).1, norm_sq_eq_integral_norm_sq f]
  exact (memLp_indicator_annulus_aPlusTerm n r R i (Lp.memLp f)).2

private theorem cs_memLp_two_real {w φ : Vec3 → ℝ} (hw : MemLp w 2 volume) (hφ : MemLp φ 2 volume) :
    Integrable (fun q ↦ w q * φ q) volume ∧
      (∫ q, w q * φ q) ≤ Real.sqrt (∫ q, w q ^ 2) * Real.sqrt (∫ q, φ q ^ 2) := by
  let W : Lp ℝ 2 (volume : Measure Vec3) := hw.toLp w
  let Φ : Lp ℝ 2 (volume : Measure Vec3) := hφ.toLp φ
  have hmul_ae : (fun q : Vec3 ↦ inner ℝ (W q) (Φ q)) =ᵐ[volume] fun q ↦ w q * φ q := by
    filter_upwards [MemLp.coeFn_toLp hw, MemLp.coeFn_toLp hφ] with q hwq hφq
    change W q = w q at hwq; change Φ q = φ q at hφq; simp [hwq, hφq, mul_comm]
  have hnorm : ∀ (u : Vec3 → ℝ) (hu : MemLp u 2 volume), ‖hu.toLp u‖ = Real.sqrt (∫ q, u q ^ 2) :=
    fun u hu ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (hu.toLp u)), ← real_inner_self_eq_norm_sq, L2.inner_def]
      exact congrArg Real.sqrt (integral_congr_ae ((MemLp.coeFn_toLp hu).mono fun q hq ↦ by
        dsimp only; rw [hq]; simp [sq]))
  refine ⟨(L2.integrable_inner W Φ).congr hmul_ae, ?_⟩
  rw [← integral_congr_ae hmul_ae, ← L2.inner_def, ← hnorm w hw, ← hnorm φ hφ]
  exact real_inner_le_norm W Φ

private theorem ae_integrable_and_memLp_aMinusTerm_cutoff (n : ℕ) (r R : ℝ) (i : Fin (n + 1))
    {g : ConfigSpace (n + 1) → ℂ} (hg : MemLp g 2 volume) :
    (∀ᵐ x : ConfigSpace n ∂volume, Integrable (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      (annSet (n + 1) r R).indicator g (insertCoord i q x.1, x.2 - q)) volume) ∧
      MemLp ((annSet n r R).indicator (aMinusTerm n i ((annSet (n + 1) r R).indicator g)))
        2 volume ∧
      (∫ x : ConfigSpace n,
        ‖(annSet n r R).indicator (aMinusTerm n i ((annSet (n + 1) r R).indicator g)) x‖ ^ 2) ≤
        (n + 1 : ℝ)⁻¹ * (2 * Real.pi * max R 0 ^ 2) * ∫ y : ConfigSpace (n + 1), ‖g y‖ ^ 2 := by
  set g₁ := (annSet (n + 1) r R).indicator g; set R₀ := max R 0
  have hg₁ := hg.indicator (measurableSet_annulusProd (n + 1) r R).nullMeasurableSet
  set w : Vec3 → ℝ := (ball3 R₀).indicator fun q ↦ (Real.sqrt ‖q‖)⁻¹
  have hw_sq_eq : (fun q : Vec3 ↦ w q ^ 2) = (ball3 R₀).indicator fun q ↦ ‖q‖⁻¹ := by
    ext q; by_cases hq : q ∈ ball3 R₀ <;> simp [w, hq, inv_pow, Real.sq_sqrt (norm_nonneg q)]
  have hw_lp : MemLp w 2 volume := by
    have hm : Measurable fun q : Vec3 ↦ (Real.sqrt ‖q‖)⁻¹ := by fun_prop
    rw [memLp_two_iff_integrable_sq (hm.indicator (measurableSet_ball3 R₀)).aestronglyMeasurable,
      hw_sq_eq]
    exact (integrable_indicator_iff (measurableSet_ball3 R₀)).mpr (integrableOn_inv_norm_ball3 R₀)
  have hw_int_sq : (∫ q : Vec3, w q ^ 2) = 2 * Real.pi * R₀ ^ 2 := by
    rw [hw_sq_eq, MeasureTheory.integral_indicator (measurableSet_ball3 R₀),
      integral_ball3_inv_norm (le_max_right R 0)]
  have hg_sq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hg₁_sq := (memLp_two_iff_integrable_sq_norm hg₁.aestronglyMeasurable).mp hg₁
  have hcomp_sq : Integrable (fun xq : ConfigSpace n × Vec3 ↦
      ‖g₁ (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)‖ ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_insertCoord_sub i).integrable_comp_of_integrable hg₁_sq
  have hcomp_aesm : AEStronglyMeasurable
      (fun xq : ConfigSpace n × Vec3 ↦ g₁ (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hg₁.aestronglyMeasurable.comp_measurePreserving (measurePreserving_insertCoord_sub i)
  have hbound_q : ∀ (x : ConfigSpace n) (q : Vec3),
      ‖(((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g₁ (insertCoord i q x.1, x.2 - q)‖ =
        w q * ‖g₁ (insertCoord i q x.1, x.2 - q)‖ := fun x q ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hq : q ∈ ball3 R₀
    · simp [w, hq]
    · have hnotS₁ : (insertCoord i q x.1, x.2 - q) ∉ annSet (n + 1) r R := fun hmem ↦ hq
        (annulus3_subset_ball3_max r R ((insertCoord_mem_annulusBox_iff i r R q x.1).mp hmem.1).1)
      simp [w, hq, g₁, Set.indicator_of_notMem hnotS₁]
  have hae_cs : ∀ᵐ x : ConfigSpace n ∂volume,
      Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * g₁ (insertCoord i q x.1, x.2 - q)) volume ∧
      ‖(annSet n r R).indicator (aMinusTerm n i g₁) x‖ ^ 2 ≤
        ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2)) *
          ∫ q : Vec3, ‖g₁ (insertCoord i q x.1, x.2 - q)‖ ^ 2 := by
    filter_upwards [hcomp_aesm.prodMk_left.and hcomp_sq.prod_right_ae] with x ⟨hfg_aesm, hφ_sq⟩
    set φ : Vec3 → ℝ := fun q ↦ ‖g₁ (insertCoord i q x.1, x.2 - q)‖
    obtain ⟨hmul_int, hint_le⟩ :=
      cs_memLp_two_real hw_lp ((memLp_two_iff_integrable_sq hfg_aesm.norm).mpr hφ_sq)
    refine ⟨hmul_int.mono' ((by fun_prop : Measurable fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ)).aestronglyMeasurable.mul hfg_aesm)
      (Eventually.of_forall fun q ↦ (hbound_q x q).le), ?_⟩
    have hnorm_term : ‖(annSet n r R).indicator (aMinusTerm n i g₁) x‖ ≤
        (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt (∫ q, w q ^ 2) * Real.sqrt (∫ q, φ q ^ 2)) := by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [aMinusTerm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
      simp_rw [hbound_q x]; exact hint_le
    calc ‖(annSet n r R).indicator (aMinusTerm n i g₁) x‖ ^ 2
        ≤ ((Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt (∫ q, w q ^ 2) * Real.sqrt (∫ q, φ q ^ 2))) ^ 2 :=
          by gcongr
      _ = ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2)) * ∫ q : Vec3, φ q ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), hw_int_sq,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
  have hae_bd := hae_cs.mono fun _ h ↦ h.2
  have haesm_term := (AEStronglyMeasurable.aMinusTerm i hg₁.aestronglyMeasurable).indicator
    (measurableSet_annulusProd n r R)
  have hdom_int := hcomp_sq.integral_prod_left.const_mul ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2))
  have hterm_sq_int : Integrable (fun x ↦ ‖(annSet n r R).indicator (aMinusTerm n i g₁) x‖ ^ 2)
      volume := hdom_int.mono' (haesm_term.norm.pow 2)
    (hae_bd.mono fun _ hx ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hx)
  refine ⟨hae_cs.mono fun _ h ↦ h.1,
    (memLp_two_iff_integrable_sq_norm haesm_term).mpr hterm_sq_int, ?_⟩
  calc (∫ x : ConfigSpace n, ‖(annSet n r R).indicator (aMinusTerm n i g₁) x‖ ^ 2)
      ≤ ∫ x : ConfigSpace n, ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2)) *
          ∫ q : Vec3, ‖g₁ (insertCoord i q x.1, x.2 - q)‖ ^ 2 :=
        integral_mono_ae hterm_sq_int hdom_int hae_bd
    _ = ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2)) *
          ∫ xq : ConfigSpace n × Vec3, ‖g₁ (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)‖ ^ 2 := by
        rw [integral_const_mul, ← integral_prod _ hcomp_sq, ← Measure.volume_eq_prod]
    _ = ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2)) * ∫ y : ConfigSpace (n + 1), ‖g₁ y‖ ^ 2 :=
        congrArg _ (integral_comp_mp (measurePreserving_insertCoord_sub i)
          hg₁_sq.aestronglyMeasurable)
    _ ≤ (n + 1 : ℝ)⁻¹ * (2 * Real.pi * R₀ ^ 2) * ∫ y : ConfigSpace (n + 1), ‖g y‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono hg₁_sq hg_sq fun y ↦ ?_) (by positivity)
        have : ‖g₁ y‖ ≤ ‖g y‖ := norm_indicator_le_norm_self _ _; gcongr

/-- `cutoffAMinusFn n r R` maps $L^2(\mathrm{ConfigSpace}\, (n + 1))$ into
$L^2(\mathrm{ConfigSpace}\, n)$. -/
theorem memLp_cutoffAMinusFn {n : ℕ} (r R : ℝ) {g : ConfigSpace (n + 1) → ℂ}
    (hg : MemLp g 2 volume) : MemLp (cutoffAMinusFn n r R g) 2 volume := by
  have hsum : cutoffAMinusFn n r R g = fun x ↦ ∑ i : Fin (n + 1),
      (annSet n r R).indicator (aMinusTerm n i ((annSet (n + 1) r R).indicator g)) x := by
    ext x; by_cases hx : x ∈ annSet n r R <;> simp [cutoffAMinusFn_apply, hx, aMinusSector_apply]
  exact hsum ▸ memLp_finset_sum_aux Finset.univ fun i _ ↦
    (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i hg).2.1

private def cutoffMinusTermLp (n : ℕ) (r R : ℝ) (i : Fin (n + 1)) (g : SectorHilbert (n + 1)) :
    SectorHilbert n :=
  (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).2.1.toLp
    ((annSet n r R).indicator (aMinusTerm n i ((annSet (n + 1) r R).indicator g)))

private theorem toLp_cutoffAMinusFn_eq_sum {n : ℕ} (r R : ℝ) (g : SectorHilbert (n + 1)) :
    (memLp_cutoffAMinusFn r R (Lp.memLp g)).toLp (cutoffAMinusFn n r R g) =
      ∑ i : Fin (n + 1), cutoffMinusTermLp n r R i g := by
  apply toLp_eq_of_ae
  filter_upwards [lp_coeFn_finset_sum_aux Finset.univ (fun i ↦ cutoffMinusTermLp n r R i g),
    eventually_all.mpr fun i ↦ MemLp.coeFn_toLp
      (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).2.1] with x hSum hVi
  rw [hSum]; dsimp only [cutoffMinusTermLp]; rw [Finset.sum_congr rfl fun i _ ↦ hVi i]
  by_cases hx : x ∈ annSet n r R <;> simp [cutoffAMinusFn_apply, hx, aMinusSector_apply]

private theorem norm_cutoffAMinusFn_toLp_le {n : ℕ} (r R : ℝ) (g : SectorHilbert (n + 1)) :
    ‖(memLp_cutoffAMinusFn r R (Lp.memLp g)).toLp (cutoffAMinusFn n r R g)‖ ≤
      Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * ‖g‖ := by
  rw [toLp_cutoffAMinusFn_eq_sum]; refine norm_sum_sector_le_sqrt _ (norm_nonneg g) fun i ↦ ?_
  rw [cutoffMinusTermLp, ← integral_norm_sq_of_memLp
    (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).2.1,
    norm_sq_eq_integral_norm_sq g]
  exact (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).2.2

/-- Continuous linear UV/IR cutoff creation operator
$\hat A^{(r,R)+}_n : L^2(\mathrm{ConfigSpace}\, n) \to L^2(\mathrm{ConfigSpace}\, (n + 1))$. -/
def cutoffAPlusLp (n : ℕ) (r R : ℝ) : SectorHilbert n →L[ℂ] SectorHilbert (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_cutoffAPlusFn r R (Lp.memLp f)).toLp (cutoffAPlusFn n r R f)
      map_add' := fun f g ↦ toLp_add_of_ae _ _ _ <|
        (cutoffAPlusFn_congr_ae r R (Lp.coeFn_add f g)).mono fun x hx ↦ by
          rw [hx]; by_cases h : x ∈ annSet (n + 1) r R <;>
            simp [cutoffAPlusFn_apply, aPlusSector_add, h]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        exact toLp_smul_of_ae c _ _ <|
          (cutoffAPlusFn_congr_ae r R (Lp.coeFn_smul c f)).mono fun x hx ↦ by
            rw [hx]; by_cases h : x ∈ annSet (n + 1) r R <;>
              simp [cutoffAPlusFn_apply, aPlusSector_smul, h] }
    (Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2)) (norm_cutoffAPlusFn_toLp_le r R)

/-- Continuous linear UV/IR cutoff annihilation operator
$\hat A^{(r,R)-}_{n+1} : L^2(\mathrm{ConfigSpace}\, (n + 1)) \to L^2(\mathrm{ConfigSpace}\, n)$. -/
def cutoffAMinusLp (n : ℕ) (r R : ℝ) : SectorHilbert (n + 1) →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_cutoffAMinusFn r R (Lp.memLp g)).toLp (cutoffAMinusFn n r R g)
      map_add' := fun f g ↦ toLp_add_of_ae _ _ _ <| by
        have hind : (annSet (n + 1) r R).indicator
              ((f : ConfigSpace (n + 1) → ℂ) + (g : ConfigSpace (n + 1) → ℂ)) =
            (annSet (n + 1) r R).indicator f + (annSet (n + 1) r R).indicator g := by
          ext y; by_cases hy : y ∈ annSet (n + 1) r R <;> simp [hy]
        filter_upwards [cutoffAMinusFn_congr_ae r R (Lp.coeFn_add f g), aMinusSector_add_ae
          (fun i ↦ (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp f)).1)
          (fun i ↦ (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).1)]
          with x h4 hsec
        rw [h4, cutoffAMinusFn_apply, show annulusBox (n + 1) r R ×ˢ Set.univ =
          annSet (n + 1) r R from rfl, hind]
        by_cases hx : x ∈ annSet n r R
        · simp only [cutoffAMinusFn_apply, Set.indicator_of_mem hx]; exact hsec
        · simp [cutoffAMinusFn_apply, Set.indicator_of_notMem hx]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply]; refine toLp_smul_of_ae c _ _ ?_
        have hind : (annSet (n + 1) r R).indicator (c • (g : ConfigSpace (n + 1) → ℂ)) =
            c • (annSet (n + 1) r R).indicator g := by
          ext y; by_cases hy : y ∈ annSet (n + 1) r R <;> simp [hy]
        exact (cutoffAMinusFn_congr_ae r R (Lp.coeFn_smul c g)).mono fun x hx ↦ by
          rw [hx, cutoffAMinusFn_apply, show annulusBox (n + 1) r R ×ˢ Set.univ =
            annSet (n + 1) r R from rfl, hind, aMinusSector_smul]
          by_cases hx : x ∈ annSet n r R <;> simp [cutoffAMinusFn_apply, hx] }
    (Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2)) (norm_cutoffAMinusFn_toLp_le r R)

/-- Almost-everywhere characterization of `cutoffAPlusLp`. -/
theorem coeFn_cutoffAPlusLp (n : ℕ) (r R : ℝ) (f : SectorHilbert n) :
    cutoffAPlusLp n r R f =ᵐ[volume] cutoffAPlusFn n r R f :=
  MemLp.coeFn_toLp (memLp_cutoffAPlusFn r R (Lp.memLp f))

/-- Almost-everywhere characterization of `cutoffAMinusLp`. -/
theorem coeFn_cutoffAMinusLp (n : ℕ) (r R : ℝ) (g : SectorHilbert (n + 1)) :
    cutoffAMinusLp n r R g =ᵐ[volume] cutoffAMinusFn n r R g :=
  MemLp.coeFn_toLp (memLp_cutoffAMinusFn r R (Lp.memLp g))

/-- Explicit $L^2$ norm bound for `cutoffAPlusLp`. -/
theorem norm_cutoffAPlusLp_apply_le (n : ℕ) (r R : ℝ) (f : SectorHilbert n) :
    ‖cutoffAPlusLp n r R f‖ ≤ Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * ‖f‖ :=
  norm_cutoffAPlusFn_toLp_le r R f

/-- Explicit operator norm bound for `cutoffAPlusLp`. -/
theorem norm_cutoffAPlusLp_le (n : ℕ) (r R : ℝ) :
    ‖cutoffAPlusLp n r R‖ ≤ Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_cutoffAPlusLp_apply_le n r R)

/-- Explicit $L^2$ norm bound for `cutoffAMinusLp`. -/
theorem norm_cutoffAMinusLp_apply_le (n : ℕ) (r R : ℝ) (g : SectorHilbert (n + 1)) :
    ‖cutoffAMinusLp n r R g‖ ≤ Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) * ‖g‖ :=
  norm_cutoffAMinusFn_toLp_le r R g

/-- Explicit operator norm bound for `cutoffAMinusLp`. -/
theorem norm_cutoffAMinusLp_le (n : ℕ) (r R : ℝ) :
    ‖cutoffAMinusLp n r R‖ ≤ Real.sqrt (2 * Real.pi * (n + 1 : ℝ) * max R 0 ^ 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_cutoffAMinusLp_apply_le n r R)

/-- `cutoffAPlusLp n r R f` vanishes a.e. outside `annulusBox (n + 1) r R ×ˢ Set.univ`. -/
theorem indicator_annulusBox_cutoffAPlusLp_ae (n : ℕ) (r R : ℝ) (f : SectorHilbert n) :
    (annulusBox (n + 1) r R ×ˢ (Set.univ : Set Vec3)).indicator
        (cutoffAPlusLp n r R f : ConfigSpace (n + 1) → ℂ) =ᵐ[volume] cutoffAPlusLp n r R f := by
  filter_upwards [coeFn_cutoffAPlusLp n r R f] with x hx
  by_cases hmem : x ∈ annSet (n + 1) r R <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem, hx]

/-- `cutoffAMinusLp n r R g` vanishes a.e. outside `annulusBox n r R ×ˢ Set.univ`. -/
theorem indicator_annulusBox_cutoffAMinusLp_ae (n : ℕ) (r R : ℝ) (g : SectorHilbert (n + 1)) :
    (annulusBox n r R ×ˢ (Set.univ : Set Vec3)).indicator
        (cutoffAMinusLp n r R g : ConfigSpace n → ℂ) =ᵐ[volume] cutoffAMinusLp n r R g := by
  filter_upwards [coeFn_cutoffAMinusLp n r R g] with x hx
  by_cases hmem : x ∈ annSet n r R <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hmem, hx]

/-- **Cutoff Symmetry** (`\label{cut_off_symmetry}`): for all $n \in \mathbb{N}$ and radial bounds
$r, R \in \mathbb{R}$, $\hat A^{(r,R)+}_n$ and $\hat A^{(r,R)-}_{n+1}$ are Hilbert-space adjoints:
$\langle \hat A^{(r,R)+}_n f \mid g \rangle = \langle f \mid \hat A^{(r,R)-}_{n+1} g \rangle$. -/
theorem inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp (n : ℕ) (r R : ℝ)
    (f : SectorHilbert n) (g : SectorHilbert (n + 1)) :
    inner ℂ (cutoffAPlusLp n r R f) g = inner ℂ f (cutoffAMinusLp n r R g) := by
  set g₁ := (annSet (n + 1) r R).indicator (g : ConfigSpace (n + 1) → ℂ)
  change inner ℂ ((memLp_cutoffAPlusFn r R (Lp.memLp f)).toLp (cutoffAPlusFn n r R f)) g =
    inner ℂ f ((memLp_cutoffAMinusFn r R (Lp.memLp g)).toLp (cutoffAMinusFn n r R g))
  rw [toLp_cutoffAPlusFn_eq_sum, toLp_cutoffAMinusFn_eq_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sector_inner_eq_integral, sector_inner_eq_integral]
  have hL_ae : (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ (cutoffPlusTermLp n r R i f y) * g y) =ᵐ[volume]
      fun y ↦ starRingEnd ℂ ((annSet (n + 1) r R).indicator (aPlusTerm n i f) y) * g y :=
    (MemLp.coeFn_toLp (memLp_indicator_annulus_aPlusTerm n r R i (Lp.memLp f)).1).mono
      fun _ hy ↦ by dsimp only [cutoffPlusTermLp] at hy ⊢; rw [hy]
  have hR_ae : (fun x : ConfigSpace n ↦
      starRingEnd ℂ (f x) * cutoffMinusTermLp n r R i g x) =ᵐ[volume]
      fun x ↦ starRingEnd ℂ (f x) * (annSet n r R).indicator (aMinusTerm n i g₁) x :=
    (MemLp.coeFn_toLp
      (ae_integrable_and_memLp_aMinusTerm_cutoff n r R i (Lp.memLp g)).2.1).mono
      fun _ hx ↦ by dsimp only [cutoffMinusTermLp] at hx ⊢; rw [hx]
  have hL_int : Integrable (fun y : ConfigSpace (n + 1) ↦
      starRingEnd ℂ ((annSet (n + 1) r R).indicator (aPlusTerm n i f) y) * g y) volume :=
    (L2.integrable_inner (𝕜 := ℂ) (cutoffPlusTermLp n r R i f) g).congr
      (hL_ae.mono fun _ hy ↦ by simpa [RCLike.inner_apply, mul_comm] using hy)
  rw [integral_congr_ae hL_ae, integral_congr_ae hR_ae]
  have hmp := measurePreserving_insertCoord_sub (n := n) i
  have hcomp_int : Integrable (fun xq : ConfigSpace n × Vec3 ↦
      starRingEnd ℂ ((annSet (n + 1) r R).indicator (aPlusTerm n i f)
        (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) *
        g (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hmp.integrable_comp_of_integrable hL_int
  have hpw : (fun xq : ConfigSpace n × Vec3 ↦
        starRingEnd ℂ ((annSet (n + 1) r R).indicator (aPlusTerm n i f)
          (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) *
          g (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) = fun xq : ConfigSpace n × Vec3 ↦
        (annSet n r R).indicator (fun x ↦ starRingEnd ℂ (f x)) xq.1 *
          ((((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) * ((((Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ) *
            g₁ (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2))) := by
    ext ⟨x, q⟩; by_cases hx : x ∈ annSet n r R
    · by_cases hq : q ∈ annulus3 r R
      · have hmem : (insertCoord i q x.1, x.2 - q) ∈ annSet (n + 1) r R :=
          ⟨(insertCoord_mem_annulusBox_iff i r R q x.1).mpr ⟨hq, hx.1⟩, trivial⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx, aPlusTerm_apply]
        simp only [g₁, Set.indicator_of_mem hmem, insertCoord_apply_self,
          removeCoord_insertCoord_self, sub_add_cancel, map_mul, Complex.conj_ofReal, mul_inv]
        push_cast; ring
      · have hnot : (insertCoord i q x.1, x.2 - q) ∉ annSet (n + 1) r R := fun h ↦
          hq ((insertCoord_mem_annulusBox_iff i r R q x.1).mp h.1).1
        simp [g₁, Set.indicator_of_notMem hnot]
    · have hnot : (insertCoord i q x.1, x.2 - q) ∉ annSet (n + 1) r R := fun h ↦
        hx ⟨((insertCoord_mem_annulusBox_iff i r R q x.1).mp h.1).2, trivial⟩
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
  rw [← integral_comp_mp hmp hL_int.aestronglyMeasurable]
  change (∫ xq : ConfigSpace n × Vec3,
      starRingEnd ℂ ((annSet (n + 1) r R).indicator (aPlusTerm n i f)
        (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) *
        g (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2)) = _
  rw [hpw] at hcomp_int
  rw [Measure.volume_eq_prod, hpw, integral_prod _ hcomp_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [integral_const_mul, integral_const_mul]
  by_cases hx : x ∈ annSet n r R <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, aMinusTerm_apply]

/-- Conjugate form of cutoff symmetry:
$\langle \hat A^{(r,R)-}_{n+1} g \mid f \rangle = \langle g \mid \hat A^{(r,R)+}_n f \rangle$. -/
theorem inner_cutoffAMinusLp_eq_inner_cutoffAPlusLp (n : ℕ) (r R : ℝ)
    (f : SectorHilbert n) (g : SectorHilbert (n + 1)) :
    inner ℂ (cutoffAMinusLp n r R g) f = inner ℂ g (cutoffAPlusLp n r R f) := by
  rw [← inner_conj_symm (cutoffAMinusLp n r R g) f,
    ← inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp, inner_conj_symm]

/-- Finite-sector partial sum $\langle \hat A^{(r,R)} \phi \mid \psi \rangle_N$ (`main.tex` line
1611) with $\hat A^{(r,R)+}_{-1} = 0$. -/
def cutoffInnerLeft (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), match n with
    | 0 => inner ℂ (cutoffAMinusLp 0 r R (φ 1)) (ψ 0)
    | m + 1 => inner ℂ (cutoffAPlusLp m r R (φ m)) (ψ (m + 1)) +
        inner ℂ (cutoffAMinusLp (m + 1) r R (φ (m + 2))) (ψ (m + 1))

/-- Finite-sector partial sum $\langle \phi \mid \hat A^{(r,R)} \psi \rangle_N$ (`main.tex` line
1617) with $\hat A^{(r,R)+}_{-1} = 0$. -/
def cutoffInnerRight (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), match n with
    | 0 => inner ℂ (φ 0) (cutoffAMinusLp 0 r R (ψ 1))
    | m + 1 => inner ℂ (φ (m + 1)) (cutoffAPlusLp m r R (ψ m)) +
        inner ℂ (φ (m + 1)) (cutoffAMinusLp (m + 1) r R (ψ (m + 2)))

theorem cutoffInnerLeft_def (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) :
    cutoffInnerLeft r R φ ψ N = ∑ n ∈ Finset.range (N + 1), match n with
      | 0 => inner ℂ (cutoffAMinusLp 0 r R (φ 1)) (ψ 0)
      | m + 1 => inner ℂ (cutoffAPlusLp m r R (φ m)) (ψ (m + 1)) +
          inner ℂ (cutoffAMinusLp (m + 1) r R (φ (m + 2))) (ψ (m + 1)) := by rfl

theorem cutoffInnerRight_def (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) :
    cutoffInnerRight r R φ ψ N = ∑ n ∈ Finset.range (N + 1), match n with
      | 0 => inner ℂ (φ 0) (cutoffAMinusLp 0 r R (ψ 1))
      | m + 1 => inner ℂ (φ (m + 1)) (cutoffAPlusLp m r R (ψ m)) +
          inner ℂ (φ (m + 1)) (cutoffAMinusLp (m + 1) r R (ψ (m + 2))) := by rfl

@[simp] theorem cutoffInnerLeft_zero (r R : ℝ) (φ ψ : FockHilbert) :
    cutoffInnerLeft r R φ ψ 0 = inner ℂ (cutoffAMinusLp 0 r R (φ 1)) (ψ 0) := by
  simp [cutoffInnerLeft_def]

@[simp] theorem cutoffInnerLeft_succ (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) :
    cutoffInnerLeft r R φ ψ (N + 1) = cutoffInnerLeft r R φ ψ N +
      (inner ℂ (cutoffAPlusLp N r R (φ N)) (ψ (N + 1)) +
        inner ℂ (cutoffAMinusLp (N + 1) r R (φ (N + 2))) (ψ (N + 1))) :=
  Finset.sum_range_succ _ (N + 1)

@[simp] theorem cutoffInnerRight_zero (r R : ℝ) (φ ψ : FockHilbert) :
    cutoffInnerRight r R φ ψ 0 = inner ℂ (φ 0) (cutoffAMinusLp 0 r R (ψ 1)) := by
  simp [cutoffInnerRight_def]

@[simp] theorem cutoffInnerRight_succ (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) :
    cutoffInnerRight r R φ ψ (N + 1) = cutoffInnerRight r R φ ψ N +
      (inner ℂ (φ (N + 1)) (cutoffAPlusLp N r R (ψ N)) +
        inner ℂ (φ (N + 1)) (cutoffAMinusLp (N + 1) r R (ψ (N + 2)))) :=
  Finset.sum_range_succ _ (N + 1)

/-- **Repaired Cutoff Telescoping Identity**: for all $r, R \in \mathbb{R}$,
$\phi, \psi \in \mathbf{H}$, and $N \in \mathbb{N}$, all interior sector inner products cancel by
cutoff symmetry, leaving the difference (not sum) of the two boundary terms at sector $N$. -/
theorem cutoff_inner_telescoping_sub (r R : ℝ) (φ ψ : FockHilbert) (N : ℕ) :
    cutoffInnerLeft r R φ ψ N - cutoffInnerRight r R φ ψ N =
      inner ℂ (cutoffAMinusLp N r R (φ (N + 1))) (ψ N) -
        inner ℂ (φ N) (cutoffAMinusLp N r R (ψ (N + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [cutoffInnerLeft_succ, cutoffInnerRight_succ]
    have h1 := inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp N r R (φ N) (ψ (N + 1))
    have h2 := inner_cutoffAMinusLp_eq_inner_cutoffAPlusLp N r R (ψ N) (φ (N + 1))
    linear_combination ih + h1 + h2

private theorem exists_cutoffAPlusLp_ne_zero (N : ℕ) {r R : ℝ} (hrR : r < R) (hR : 0 < R) :
    ∃ f : SectorHilbert N, cutoffAPlusLp N r R f ≠ 0 := by
  set S_N := annulusBox N r R ×ˢ ball3 (R + 1)
  have hSN_meas : MeasurableSet S_N := (measurableSet_annulusBox N r R).prod (measurableSet_ball3 _)
  have hSN_fin : (volume : Measure (ConfigSpace N)) S_N ≠ (⊤ : ENNReal) := by
    have hsub : ballBox N R ⊆ Metric.ball (0 : PhotonMomenta N) (max R 1) := fun k hk ↦ by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by positivity)]
      exact fun j ↦ ((mem_ballBox_iff N R k).mp hk j).trans_le (le_max_left R 1)
    refine ne_of_lt (lt_of_le_of_lt
      (measure_mono (Set.prod_mono (annulusBox_subset_ballBox N r R) Subset.rfl)) ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, ball3_def]
    exact ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)
      measure_ball_lt_top
  let f : SectorHilbert N := indicatorConstLp 2 hSN_meas hSN_fin (1 : ℂ)
  refine ⟨f, fun hzero ↦ ?_⟩
  have hplus_zero : cutoffAPlusFn N r R (S_N.indicator 1) =ᵐ[volume] 0 :=
    ((cutoffAPlusFn_congr_ae r R indicatorConstLp_coeFn).symm.trans
      (coeFn_cutoffAPlusLp N r R f).symm).trans (hzero ▸ Lp.coeFn_zero ℂ 2 volume)
  let r₀ := max r 0
  have hlt : r₀ < R := max_lt hrR hR
  have hnn : 0 ≤ r₀ := le_max_right r 0
  have hv₀_mem : ((r₀ + R) / 2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      (fun k : Vec3 ↦ ‖k‖) ⁻¹' Set.Ioo r₀ R := by
    rw [Set.mem_preimage, norm_smul, Real.norm_of_nonneg (by linarith)]
    simp only [PiLp.norm_single, norm_one, mul_one, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
  let U : Set (ConfigSpace (N + 1)) :=
    (Set.pi Set.univ fun _ : Fin (N + 1) ↦ (fun k : Vec3 ↦ ‖k‖) ⁻¹' Set.Ioo r₀ R) ×ˢ
      Metric.ball (0 : Vec3) 1
  have hU_open : IsOpen U :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo.preimage continuous_norm).prod
      Metric.isOpen_ball
  have hU_ne : U.Nonempty := ⟨(fun _ ↦ _, 0), fun _ _ ↦ hv₀_mem, Metric.mem_ball_self zero_lt_one⟩
  have hU_nz : ∀ x ∈ U, cutoffAPlusFn N r R (S_N.indicator 1) x ≠ 0 := fun x ⟨hxk, hxp⟩ ↦ by
    have hxj : ∀ j : Fin (N + 1), r₀ < ‖x.1 j‖ ∧ ‖x.1 j‖ < R := fun j ↦ hxk j (Set.mem_univ j)
    have hx_ann : x ∈ annSet (N + 1) r R := ⟨(mem_annulusBox_iff _ _ _ _).mpr fun j ↦
      ⟨(hxj j).2, (le_max_left r 0).trans (hxj j).1.le⟩, trivial⟩
    rw [cutoffAPlusFn_apply, Set.indicator_of_mem hx_ann, aPlusSector_apply]
    have hre_pos : 0 < (∑ i : Fin (N + 1), aPlusTerm N i (S_N.indicator 1) x).re := by
      rw [Complex.re_sum]; refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
      have hrem : (removeCoord i x.1, x.2 + x.1 i) ∈ S_N :=
        ⟨(mem_annulusBox_iff _ _ _ _).mpr fun j ↦ by
            simpa using ⟨(hxj (i.succAbove j)).2, (le_max_left r 0).trans (hxj _).1.le⟩,
          (mem_ball3_iff _ _).mpr (by
            have hp1 : ‖x.2‖ < 1 := by simpa [dist_eq_norm] using hxp
            linarith [norm_add_le x.2 (x.1 i), (hxj i).2])⟩
      rw [aPlusTerm_apply, Set.indicator_of_mem hrem, Pi.one_apply, mul_one, Complex.ofReal_re]
      have : 0 < ‖x.1 i‖ := hnn.trans_lt (hxj i).1; positivity
    intro hsum_eq; rw [hsum_eq, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  exact (hU_open.measure_ne_zero volume hU_ne)
    (measure_mono_null (fun x hx ↦ hU_nz x hx) (ae_iff.mp hplus_zero))

/-- **Counterexample to the `+` Sign in Section 7 Telescoping** (`main.tex` lines 1627–1629 and
Eq. `\label{limit_of_symmetry_diviation}`): for every $R > 1$ (with the Section 7 cutoff
$r = 1/R$) and every $N \in \mathbb{N}$, there exist states $\phi, \psi \in \mathbf{H}$ for which
$\langle \hat A^R \phi \mid \psi \rangle_N - \langle \phi \mid \hat A^R \psi \rangle_N$ is
strictly unequal to $\langle \hat A^{R-}_{N+1} \phi_{N+1} \mid \psi_N \rangle +
\langle \phi_N \mid \hat A^{R-}_{N+1} \psi_{N+1} \rangle$. -/
theorem exists_cutoff_inner_telescoping_add_ne {R : ℝ} (hR : 1 < R) (N : ℕ) :
    ∃ φ ψ : FockHilbert,
      cutoffInnerLeft (1 / R) R φ ψ N - cutoffInnerRight (1 / R) R φ ψ N ≠
        inner ℂ (cutoffAMinusLp N (1 / R) R (φ (N + 1))) (ψ N) +
          inner ℂ (φ N) (cutoffAMinusLp N (1 / R) R (ψ (N + 1))) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  obtain ⟨f, hf_ne⟩ :=
    exists_cutoffAPlusLp_ne_zero N (show 1 / R < R by rw [div_lt_iff₀ hR_pos]; nlinarith) hR_pos
  let g : SectorHilbert (N + 1) := cutoffAPlusLp N (1 / R) R f
  let φ : FockHilbert := ketSector N f + ketSector (N + 1) g
  refine ⟨φ, φ, ?_⟩
  have hφN : φ N = f := by
    change ketSector N f N + ketSector (N + 1) g N = f
    rw [ketSector_apply_self, ketSector_apply_of_ne g (Nat.ne_of_lt (Nat.lt_succ_self N)), add_zero]
  have hφN1 : φ (N + 1) = g := by
    change ketSector N f (N + 1) + ketSector (N + 1) g (N + 1) = g
    rw [ketSector_apply_of_ne f (Nat.succ_ne_self N), ketSector_apply_self, zero_add]
  rw [cutoff_inner_telescoping_sub, hφN, hφN1]; intro heq
  have hB_zero : inner ℂ f (cutoffAMinusLp N (1 / R) R g) = 0 :=
    (mul_eq_zero.mp (show (2 : ℂ) * inner ℂ f (cutoffAMinusLp N (1 / R) R g) = 0 by
      linear_combination -heq)).resolve_left two_ne_zero
  exact hf_ne (inner_self_eq_zero.mp
    ((inner_cutoffAPlusLp_eq_inner_cutoffAMinusLp N (1 / R) R f g).trans hB_zero))

end Papers.arxiv_2311_12870
end
end
