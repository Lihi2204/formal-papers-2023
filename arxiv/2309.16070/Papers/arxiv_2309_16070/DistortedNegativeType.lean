module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Negative type and
   bi-lipschitz embeddings into Hilbert space", arXiv:2309.16070,
   https://arxiv.org/abs/2309.16070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.EuclideanDistortion.LinialLondonRabinovich

/-!
# Distorted $p$-Negative Type and Bi-Lipschitz Hilbertian Embeddings

This module formalizes Sections 1 and 2 (together with Definition 3.1) of Gavin Robertson,
*Negative type and bi-lipschitz embeddings into Hilbert space* (`arXiv:2309.16070`), building on
the semimetric $p$-negative type, centered positive semidefinite matrix, and Linial–London–
Rabinovich duality machinery in `PaperLib.Topology.MetricSpace.EuclideanDistortion`.

## Main Definitions & Results

- `HasPNegativeType`, `HasStrictPNegativeType`, `supremalPNegativeType`: Definition 1.1.
- `basic_negative_type_hilbert_iff`, `basic_negative_type_strict_of_lt`: Theorem 1.2 (Schoenberg
  embedding and Li–Weston strict nesting).
- `HasDistortionAtMost`, `mapDistortion`, `infDistortion`, `euclideanDistortion`,
  `IsScaledIsometry`: Definition 1.3 and Remark 1.4.
- `linial_london_rabinovich_finite`: Theorem 1.5 (Linial–London–Rabinovich embedding theorem).
- `euclideanDistortion_sq_eq_max_one_sSup`, `euclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg`:
  Theorem 1.6 (max-ratio Euclidean distortion formula).
- `HasDistortedPNegativeType`, `HasStrictDistortedPNegativeType`: Definition 1.7.
- `hasDistortedPNegativeType_one_iff`, `hasStrictDistortedPNegativeType_one_iff`: Proposition 2.1.
- `exists_hilbert_distortion_iff_forall_finset`: Proposition 2.2 (Wells–Williams finite
  determination).
- `hasDistortedPNegativeType_iff_exists_hilbert_embedding`: Theorem 2.3 (infinite distorted
  embedding theorem).
- `finite_distorted_embedding_tfae`: Theorem 2.4 (finite distorted embedding theorem).
- `euclideanDistortion_distPow_sq_eq_max_one_sSup`: Corollary 2.5.
- `HasDistortedPNegativeType.strict_of_lt_distortion`: Proposition 2.6 ($C$-nesting).
- `HasDistortedPNegativeType.strict_of_lt_exponent`: Theorem 2.7 ($p$-nesting).
- `IsDistortedPolygonalEquality`, `IsNonTrivialDistortedPolygonalEquality`: Definition 3.1.
-/

public section

universe u

namespace Papers.arxiv_2309_16070

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

section NegativeTypeAndDistortion

/-- **Definition 1.1 (`Negative Type Def`, `main.tex:54-59`).** A semimetric space $(X, d)$ has
*$p$-negative type* if $\sum_{i, j = 1}^n d(x_i, x_j)^p \xi_i \xi_j \le 0$ for every $n \ge 2$,
every $n$-tuple of distinct points $x_1, \dots, x_n \in X$, and every $\xi_1, \dots, \xi_n \in
\mathbb{R}$ with $\sum_{i = 1}^n \xi_i = 0$. -/
def HasPNegativeType {X : Type*} (d : X → X → ℝ) (p : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
    ∀ (ξ : Fin n → ℝ), (∑ i : Fin n, ξ i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, Metric.semimetricDistPow d p (x i) (x j) * ξ i * ξ j ≤ 0

/-- **Definition 1.1 (`Negative Type Def`, `main.tex:54-59`, strict part).** A semimetric space
$(X, d)$ has *strict $p$-negative type* if $\sum_{i, j = 1}^n d(x_i, x_j)^p \xi_i \xi_j < 0$
whenever $n \ge 2$, $x_1, \dots, x_n \in X$ are distinct, $\sum_{i = 1}^n \xi_i = 0$, and
$(\xi_1, \dots, \xi_n) \neq 0$. -/
def HasStrictPNegativeType {X : Type*} (d : X → X → ℝ) (p : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
    ∀ (ξ : Fin n → ℝ), (∑ i : Fin n, ξ i = 0) → ξ ≠ 0 →
      ∑ i : Fin n, ∑ j : Fin n, Metric.semimetricDistPow d p (x i) (x j) * ξ i * ξ j < 0

/-- **Supremal $p$-negative type (`main.tex:72`).** $\wp_X = \sup\{p \ge 0 : X \text{ has }
p\text{-negative type}\} \in [0, \infty]$. -/
noncomputable def supremalPNegativeType {X : Type*} (d : X → X → ℝ) : ℝ≥0∞ :=
  Metric.supremalSemimetricPNegativeType d

theorem supremalPNegativeType_def {X : Type*} (d : X → X → ℝ) :
    supremalPNegativeType d = Metric.supremalSemimetricPNegativeType d := by
  delta supremalPNegativeType
  rfl

private noncomputable def finsetRangeEquiv {X : Type*} [DecidableEq X] {n : ℕ}
    {x : Fin n → X} (hinj : Function.Injective x) :
    Fin n ≃ (Finset.univ.image x) :=
  Equiv.ofBijective (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (Subtype.ext_iff.mp h), fun ⟨_, hu⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i, rfl⟩⟩

private lemma finsetRangeEquiv_apply_val {X : Type*} [DecidableEq X] {n : ℕ}
    {x : Fin n → X} (hinj : Function.Injective x) (i : Fin n) :
    (finsetRangeEquiv hinj i).1 = x i :=
  rfl

theorem hasPNegativeType_iff_isSemimetricPNegativeType {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    HasPNegativeType d p ↔ Metric.IsSemimetricPNegativeType d p := by
  classical
  rw [Metric.isSemimetricPNegativeType_iff]
  refine ⟨fun h s ξ hξ ↦ ?_, fun h n _ x hinj ξ hξ ↦ ?_⟩
  · by_cases hcard : 2 ≤ s.card
    · let e : Fin s.card ≃ s := s.equivFin.symm
      let x : Fin s.card → X := fun i ↦ (e i).1
      have hx : Function.Injective x := Subtype.val_injective.comp e.injective
      let η : Fin s.card → ℝ := fun i ↦ ξ.ofLp (e i)
      have hη : ∑ i : Fin s.card, η i = 0 := by
        rw [e.sum_comp (fun a : s ↦ ξ.ofLp a)]
        exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      have hle := h s.card hcard x hx η hη
      have hsum : ⟪Metric.semimetricPDistLin (fun a b : s ↦ d a.1 b.1) p ξ, ξ⟫_ℝ =
          ∑ i : Fin s.card, ∑ j : Fin s.card,
            Metric.semimetricDistPow d p (x i) (x j) * η i * η j := by
        rw [Metric.inner_semimetricPDistLin_self,
          ← e.sum_comp (fun a : s ↦ ∑ b : s,
            Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p a b * ξ.ofLp a * ξ.ofLp b)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← e.sum_comp (fun b : s ↦
          Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p (e i) b * ξ.ofLp (e i) * ξ.ofLp b)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Metric.semimetricDistPow_def, x, η]
      rwa [hsum]
    · have hle1 : Fintype.card s ≤ 1 := by
        rw [Fintype.card_coe]
        exact Nat.lt_succ_iff.mp (not_le.mp hcard)
      have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hξ0 : ξ = 0 := by
        ext a
        have hzero := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
        have hsing : ∑ b : s, ξ.ofLp b = ξ.ofLp a :=
          Finset.sum_eq_single a (fun b _ hba ↦ absurd (Subsingleton.elim b a) hba)
            (fun ha ↦ absurd (Finset.mem_univ a) ha)
        rw [hsing] at hzero
        exact hzero
      simp [hξ0]
  · let s : Finset X := Finset.univ.image x
    let e : Fin n ≃ s := finsetRangeEquiv hinj
    let η : EuclideanSpace ℝ s := WithLp.toLp 2 fun a : s ↦ ξ (e.symm a)
    have hη : η ∈ EuclideanSpace.zeroSumSubmodule s := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff, ← e.sum_comp (fun a : s ↦ η.ofLp a)]
      simpa [η] using hξ
    have hle := h s η hη
    have hsum : ⟪Metric.semimetricPDistLin (fun a b : s ↦ d a.1 b.1) p η, η⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, Metric.semimetricDistPow d p (x i) (x j) * ξ i * ξ j := by
      rw [Metric.inner_semimetricPDistLin_self,
        ← e.sum_comp (fun a : s ↦ ∑ b : s,
          Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p a b * η.ofLp a * η.ofLp b)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp (fun b : s ↦
        Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p (e i) b * η.ofLp (e i) * η.ofLp b)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Metric.semimetricDistPow_def, η, Equiv.symm_apply_apply]
      rfl
    rwa [hsum] at hle

theorem hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType
    {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    HasStrictPNegativeType d p ↔ Metric.IsSemimetricStrictPNegativeType d p := by
  classical
  rw [Metric.isSemimetricStrictPNegativeType_iff]
  refine ⟨fun h s ξ hξ hξ_ne ↦ ?_, fun h n _ x hinj ξ hξ hξ_ne ↦ ?_⟩
  · by_cases hcard : 2 ≤ s.card
    · let e : Fin s.card ≃ s := s.equivFin.symm
      let x : Fin s.card → X := fun i ↦ (e i).1
      have hx : Function.Injective x := Subtype.val_injective.comp e.injective
      let η : Fin s.card → ℝ := fun i ↦ ξ.ofLp (e i)
      have hη : ∑ i : Fin s.card, η i = 0 := by
        rw [e.sum_comp (fun a : s ↦ ξ.ofLp a)]
        exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      have hη_ne : η ≠ 0 := by
        intro h0
        apply hξ_ne
        ext a
        have := congr_fun h0 (e.symm a)
        simpa [η] using this
      have hlt := h s.card hcard x hx η hη hη_ne
      have hsum : ⟪Metric.semimetricPDistLin (fun a b : s ↦ d a.1 b.1) p ξ, ξ⟫_ℝ =
          ∑ i : Fin s.card, ∑ j : Fin s.card,
            Metric.semimetricDistPow d p (x i) (x j) * η i * η j := by
        rw [Metric.inner_semimetricPDistLin_self,
          ← e.sum_comp (fun a : s ↦ ∑ b : s,
            Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p a b * ξ.ofLp a * ξ.ofLp b)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← e.sum_comp (fun b : s ↦
          Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p (e i) b * ξ.ofLp (e i) * ξ.ofLp b)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Metric.semimetricDistPow_def, x, η]
      rwa [hsum]
    · have hle1 : Fintype.card s ≤ 1 := by
        rw [Fintype.card_coe]
        exact Nat.lt_succ_iff.mp (not_le.mp hcard)
      have hsub : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp hle1
      exfalso
      apply hξ_ne
      ext a
      have hzero := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
      have hsing : ∑ b : s, ξ.ofLp b = ξ.ofLp a :=
        Finset.sum_eq_single a (fun b _ hba ↦ absurd (Subsingleton.elim b a) hba)
          (fun ha ↦ absurd (Finset.mem_univ a) ha)
      rw [hsing] at hzero
      exact hzero
  · let s : Finset X := Finset.univ.image x
    let e : Fin n ≃ s := finsetRangeEquiv hinj
    let η : EuclideanSpace ℝ s := WithLp.toLp 2 fun a : s ↦ ξ (e.symm a)
    have hη : η ∈ EuclideanSpace.zeroSumSubmodule s := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff, ← e.sum_comp (fun a : s ↦ η.ofLp a)]
      simpa [η] using hξ
    have hη_ne : η ≠ 0 := by
      intro h0
      apply hξ_ne
      ext i
      have := congr_arg (fun v : EuclideanSpace ℝ s ↦ v.ofLp (e i)) h0
      simpa [η, e] using this
    have hlt := h s η hη hη_ne
    have hsum : ⟪Metric.semimetricPDistLin (fun a b : s ↦ d a.1 b.1) p η, η⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, Metric.semimetricDistPow d p (x i) (x j) * ξ i * ξ j := by
      rw [Metric.inner_semimetricPDistLin_self,
        ← e.sum_comp (fun a : s ↦ ∑ b : s,
          Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p a b * η.ofLp a * η.ofLp b)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e.sum_comp (fun b : s ↦
        Metric.semimetricDistPow (fun u v : s ↦ d u.1 v.1) p (e i) b * η.ofLp (e i) * η.ofLp b)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Metric.semimetricDistPow_def, η, Equiv.symm_apply_apply]
      rfl
    rwa [hsum] at hlt

/-- **Theorem 1.2(1) (`Basic Negative Type Results`, `main.tex:63-66`).** A semimetric space
$(X, d)$ has $p$-negative type if and only if $(X, d^{p/2})$ isometrically embeds in some real
Hilbert space. -/
theorem basic_negative_type_hilbert_iff {X : Type u} {d : X → X → ℝ}
    (hd : Metric.IsSemimetric d) (p : ℝ) :
    HasPNegativeType d p ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), ∀ x y : X, dist (Φ x) (Φ y) = Metric.semimetricDistPow d (p / 2) x y := by
  rw [hasPNegativeType_iff_isSemimetricPNegativeType]
  simp_rw [dist_eq_norm]
  exact hd.isSemimetricPNegativeType_iff_exists_hilbert_embedding

/-- **Theorem 1.2(2) (`Basic Negative Type Results`, `main.tex:67`).** If $0 \le q < p$ and
$(X, d)$ has $p$-negative type, then $(X, d)$ has strict $q$-negative type. -/
theorem basic_negative_type_strict_of_lt {X : Type*} {d : X → X → ℝ}
    (hd : Metric.IsSemimetric d) {q p : ℝ} (hq : 0 ≤ q) (hqp : q < p)
    (hp : HasPNegativeType d p) : HasStrictPNegativeType d q := by
  rw [hasPNegativeType_iff_isSemimetricPNegativeType] at hp
  rw [hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType]
  exact hd.isSemimetricStrictPNegativeType_of_lt hp hq hqp

/-- **Supremal negative type attainment (`main.tex:74`).** If $\wp_X < \infty$, then $(X, d)$
has $\wp_X$-negative type. -/
theorem hasPNegativeType_supremal {X : Type*} {d : X → X → ℝ}
    (hd : Metric.IsSemimetric d) (hfin : supremalPNegativeType d ≠ ⊤) :
    HasPNegativeType d (supremalPNegativeType d).toReal := by
  rw [hasPNegativeType_iff_isSemimetricPNegativeType]
  exact Metric.isSemimetricPNegativeType_supremal hd hfin

/-- **Definition 1.3(1) (`Bilipschitz Definition`, `main.tex:85-87`).** A map $f : X \to Y$ has
*distortion at most $C$* if there exists a scaling constant $s > 0$ such that
$s\, d_X(x, y) \le d_Y(f(x), f(y)) \le s C\, d_X(x, y)$ for all $x, y \in X$. -/
def HasDistortionAtMost {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (C : ℝ) (f : X → Y) : Prop :=
  Metric.HasSemimetricDistortion dX dY C f

theorem hasDistortionAtMost_iff {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (C : ℝ) (f : X → Y) :
    HasDistortionAtMost dX dY C f ↔ Metric.HasSemimetricDistortion dX dY C f :=
  Iff.rfl

/-- **Definition 1.3(1) (`Bilipschitz Definition`, `main.tex:88`).** $\mathrm{dist}(f)$ is the
infimum of $C \ge 1$ for which $f$ has distortion at most $C$ (or $\infty$ if none exists). -/
noncomputable def mapDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (f : X → Y) : ℝ≥0∞ :=
  Metric.semimetricDistortion dX dY f

/-- **Definition 1.3(2) (`Bilipschitz Definition`, `main.tex:89`).** $c_{(Y, d_Y)}(X, d_X) =
\inf_{f : X \to Y} \mathrm{dist}(f)$. -/
noncomputable def infDistortion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) : ℝ≥0∞ :=
  Metric.infSemimetricDistortion dX dY

/-- **Definition 1.3(2) (`Bilipschitz Definition`, `main.tex:90`).** Euclidean distortion
$c_2(X, d_X) = c_{\ell^2}(X, d_X)$. -/
@[expose] noncomputable def euclideanDistortion {X : Type*} (dX : X → X → ℝ) : ℝ≥0∞ :=
  Metric.infEuclideanDistortion dX

theorem euclideanDistortion_def {X : Type*} (dX : X → X → ℝ) :
    euclideanDistortion dX = Metric.infEuclideanDistortion dX :=
  rfl

/-- **Remark 1.4 (`main.tex:93-95`).** A map $f : (X, d_X) \to (Y, d_Y)$ is a *scaled isometry*
if there exists $s > 0$ such that $d_Y(f(x), f(y)) = s\, d_X(x, y)$ for all $x, y \in X$. -/
def IsScaledIsometry {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ x y : X, dY (f x) (f y) = s * dX x y

/-- **Remark 1.4 (`main.tex:94-95`).** For a map $f : (X, d_X) \to (Y, d_Y)$ between semimetric
spaces with $|X| \ge 2$, $\mathrm{dist}(f) = 1$ if and only if $f$ is a scaled isometry. -/
theorem mapDistortion_eq_one_iff_isScaledIsometry {X Y : Type*}
    {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY) (f : X → Y) :
    mapDistortion dX dY f = 1 ↔ IsScaledIsometry dX dY f := by
  refine ⟨fun h1 ↦ ?_, fun ⟨s, hs, h⟩ ↦ ?_⟩
  · have hne : Metric.semimetricDistortion dX dY f ≠ ⊤ := by
      change mapDistortion dX dY f ≠ ⊤
      rw [h1]
      exact ENNReal.one_ne_top
    have hatt := Metric.hasSemimetricDistortion_toReal_semimetricDistortion
      hdX.nonneg hdY.nonneg hne
    change Metric.HasSemimetricDistortion dX dY (mapDistortion dX dY f).toReal f at hatt
    rw [h1, ENNReal.toReal_one] at hatt
    obtain ⟨s, hs, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hatt
    refine ⟨s, hs, fun x y ↦ ?_⟩
    obtain ⟨hlb, hub⟩ := hbound x y
    rw [mul_one] at hub
    exact le_antisymm hub hlb
  · apply le_antisymm _ (Metric.one_le_semimetricDistortion dX dY f)
    have hdist : Metric.HasSemimetricDistortion dX dY 1 f :=
      Metric.hasSemimetricDistortion_iff.mpr
        ⟨s, hs, fun x y ↦ by rw [h x y, mul_one]; exact ⟨le_rfl, le_rfl⟩⟩
    simpa only [ENNReal.ofReal_one] using Metric.semimetricDistortion_le_ofReal le_rfl hdist

/-- **Remark 1.4 (`main.tex:94`).** $p$-negative type is invariant under scaled isometries. -/
theorem HasPNegativeType.of_isScaledIsometry {X Y : Type*}
    {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : IsScaledIsometry dX dY f) {p : ℝ} (_ : 0 ≤ p)
    (hY : HasPNegativeType dY p) : HasPNegativeType dX p := by
  obtain ⟨s, hs, hscale⟩ := hf
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : s * dX x y = 0 := by rw [← hscale x y, hxy, hdY.self]
    exact ((Metric.isSemimetric_iff.mp hdX).2.1 x y).mp ((mul_eq_zero.mp h0).resolve_left hs.ne')
  have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs p
  intro n hn x hx ξ hξ
  have hle := hY n hn (f ∘ x) (hinj.comp hx) ξ hξ
  have hfactor : (∑ i : Fin n, ∑ j : Fin n,
      Metric.semimetricDistPow dY p ((f ∘ x) i) ((f ∘ x) j) * ξ i * ξ j) =
      s ^ p * ∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow dX p (x i) (x j) * ξ i * ξ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hij : x i = x j
    · simp [hij, hdX.self, hdY.self]
    · have hdx : 0 < dX (x i) (x j) := hdX.pos_of_ne hij
      have hdy : 0 < dY (f (x i)) (f (x j)) := by rw [hscale]; exact mul_pos hs hdx
      rw [Metric.semimetricDistPow_of_ne_zero hdy.ne', Metric.semimetricDistPow_of_ne_zero hdx.ne',
        hscale, Real.mul_rpow hs.le hdx.le]
      ring
  rw [hfactor] at hle
  exact nonpos_of_mul_nonpos_right hle hsp

/-- **Remark 1.4 (`main.tex:94`, strict part).** Strict $p$-negative type is invariant under
scaled isometries. -/
theorem HasStrictPNegativeType.of_isScaledIsometry {X Y : Type*}
    {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : IsScaledIsometry dX dY f) {p : ℝ} (_ : 0 ≤ p)
    (hY : HasStrictPNegativeType dY p) : HasStrictPNegativeType dX p := by
  obtain ⟨s, hs, hscale⟩ := hf
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : s * dX x y = 0 := by rw [← hscale x y, hxy, hdY.self]
    exact ((Metric.isSemimetric_iff.mp hdX).2.1 x y).mp ((mul_eq_zero.mp h0).resolve_left hs.ne')
  have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs p
  intro n hn x hx ξ hξ hξ_ne
  have hlt := hY n hn (f ∘ x) (hinj.comp hx) ξ hξ hξ_ne
  have hfactor : (∑ i : Fin n, ∑ j : Fin n,
      Metric.semimetricDistPow dY p ((f ∘ x) i) ((f ∘ x) j) * ξ i * ξ j) =
      s ^ p * ∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow dX p (x i) (x j) * ξ i * ξ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hij : x i = x j
    · simp [hij, hdX.self, hdY.self]
    · have hdx : 0 < dX (x i) (x j) := hdX.pos_of_ne hij
      have hdy : 0 < dY (f (x i)) (f (x j)) := by rw [hscale]; exact mul_pos hs hdx
      rw [Metric.semimetricDistPow_of_ne_zero hdy.ne', Metric.semimetricDistPow_of_ne_zero hdx.ne',
        hscale, Real.mul_rpow hs.le hdx.le]
      ring
  rw [hfactor] at hlt
  exact neg_of_mul_neg_right hlt hsp.le

/-- **Theorem 1.5 (`Linial London Rabinovich`, `main.tex:108-113`).** A finite semimetric space
$(X, d)$ embeds into $\mathbb{R}^{|X|}$ with distortion at most $C \ge 1$ if and only if
$\mathrm{distortedQuad}(d^2, C, Q) \le 0$ for all $Q \in \mathcal{O}_X(\mathbb{R})$. -/
theorem linial_london_rabinovich_finite {X : Type*} [Fintype X]
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ Φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)), HasDistortionAtMost d dist C Φ) ↔
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun x y ↦ d x y ^ 2) C Q ≤ 0 :=
  hd.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC

/-- **Theorem 1.6 (`main.tex:117-121`, sharp form with $\max\{1, \cdot\}$).** For a finite
semimetric space $(X, d)$ with $|X| \ge 2$,
$c_2(X, d)^2 = \max\{1, \sup_{Q \in \mathcal{O}_X^1(\mathbb{R})} \rho_d(Q)\}$. -/
theorem euclideanDistortion_sq_eq_max_one_sSup {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {d : X → X → ℝ} (hd : Metric.IsSemimetric d) :
    (euclideanDistortion d).toReal ^ 2 =
      max 1 (sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit X)) :=
  hd.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard

/-- **Theorem 1.6 (`main.tex:117-121`, non-strict $2$-negative type regime).** When $(X, d)$
has $|X| \ge 2$ and does not have strict $2$-negative type, $c_2(X, d)^2 =
\sup_{Q \in \mathcal{O}_X^1(\mathbb{R})} \rho_d(Q)$. -/
theorem euclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {d : X → X → ℝ} (hd : Metric.IsSemimetric d)
    (hnot : ¬ HasStrictPNegativeType d 2) :
    (euclideanDistortion d).toReal ^ 2 =
      sSup (Matrix.llrRatio d '' Matrix.centeredPosSemidefUnit X) := by
  rw [hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType] at hnot
  exact (hd.toReal_infEuclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg hcard hnot).2

/-- **Definition 1.7 (`Distorted pneg type def`, `main.tex:125-130`).** A semimetric space
$(X, d)$ has *$p$-negative type with distortion $C$* if
$\sum_{q_{ij} > 0} d(x_i, x_j)^p q_{ij} + C^2 \sum_{q_{ij} < 0} d(x_i, x_j)^p q_{ij} \le 0$ for all
$n \ge 2$, distinct $x_1, \dots, x_n \in X$, and $Q = (q_{ij}) \in \mathcal{O}_n(\mathbb{R})$. -/
def HasDistortedPNegativeType {X : Type*} (d : X → X → ℝ) (p C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsCenteredPosSemidef →
      Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q ≤ 0

theorem hasDistortedPNegativeType_iff {X : Type*} (d : X → X → ℝ) (p C : ℝ) :
    HasDistortedPNegativeType d p C ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
        ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsCenteredPosSemidef →
          Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q ≤ 0 :=
  Iff.rfl

/-- **Definition 1.7 (`Distorted pneg type def`, `main.tex:129-130`, strict part).** A semimetric
space $(X, d)$ has *strict $p$-negative type with distortion $C$* if strict inequality holds for
all $n \ge 2$, distinct $x_1, \dots, x_n \in X$, and nonzero $Q \in \mathcal{O}_n(\mathbb{R})$. -/
def HasStrictDistortedPNegativeType {X : Type*} (d : X → X → ℝ) (p C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsCenteredPosSemidef → Q ≠ 0 →
      Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q < 0

theorem hasStrictDistortedPNegativeType_iff {X : Type*} (d : X → X → ℝ) (p C : ℝ) :
    HasStrictDistortedPNegativeType d p C ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
        ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsCenteredPosSemidef → Q ≠ 0 →
          Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q < 0 :=
  Iff.rfl

private noncomputable def extendMatrix {X : Type*} {n : ℕ} (x : Fin n → X)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix X X ℝ := by
  classical
  exact Matrix.of fun u v ↦
    if hu : ∃ i : Fin n, x i = u then
      if hv : ∃ j : Fin n, x j = v then Q hu.choose hv.choose else 0
    else 0

private lemma extendMatrix_apply {X : Type*} {n : ℕ} {x : Fin n → X} (hinj : Function.Injective x)
    (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    extendMatrix x Q (x i) (x j) = Q i j := by
  classical
  simp only [extendMatrix, Matrix.of_apply]
  split_ifs with hi hj
  · rw [hinj hi.choose_spec, hinj hj.choose_spec]
  · exact absurd ⟨j, rfl⟩ hj
  · exact absurd ⟨i, rfl⟩ hi

private lemma extendMatrix_zero_left {X : Type*} {n : ℕ} (x : Fin n → X)
    (Q : Matrix (Fin n) (Fin n) ℝ) {u : X} (hu : ¬ ∃ i : Fin n, x i = u) (v : X) :
    extendMatrix x Q u v = 0 := by
  classical
  simp only [extendMatrix, Matrix.of_apply]
  split_ifs
  rfl

private lemma extendMatrix_zero_right {X : Type*} {n : ℕ} (x : Fin n → X)
    (Q : Matrix (Fin n) (Fin n) ℝ) (u : X) {v : X} (hv : ¬ ∃ j : Fin n, x j = v) :
    extendMatrix x Q u v = 0 := by
  classical
  simp only [extendMatrix, Matrix.of_apply]
  split_ifs <;> rfl

private lemma sum_eq_sum_range {X : Type*} [Fintype X] {n : ℕ} {x : Fin n → X}
    (hinj : Function.Injective x) (f : X → ℝ)
    (hf : ∀ u : X, (¬ ∃ i : Fin n, x i = u) → f u = 0) :
    (∑ u : X, f u) = ∑ i : Fin n, f (x i) := by
  classical
  rw [← Finset.sum_subset (Finset.univ.image x).subset_univ]
  · exact Finset.sum_image fun i _ j _ hij ↦ hinj hij
  · intro u _ hu
    rw [Finset.mem_image] at hu
    exact hf u (by push Not at hu ⊢; intro i; exact hu i (Finset.mem_univ i))

private lemma extendMatrix_isCenteredPosSemidef {X : Type*} [Fintype X] {n : ℕ}
    {x : Fin n → X} (hinj : Function.Injective x) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsCenteredPosSemidef) :
    (extendMatrix x Q).IsCenteredPosSemidef := by
  rw [Matrix.isCenteredPosSemidef_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_, fun u ↦ ?_⟩
  · ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial]
    by_cases hu : ∃ i : Fin n, x i = u <;> by_cases hv : ∃ j : Fin n, x j = v
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rw [extendMatrix_apply hinj Q j i, extendMatrix_apply hinj Q i j]
      exact (Matrix.isHermitian_iff_isSymm.mp hQ.posSemidef.isHermitian).apply i j
    · rw [extendMatrix_zero_left x Q hv u, extendMatrix_zero_right x Q u hv]
    · rw [extendMatrix_zero_right x Q v hu, extendMatrix_zero_left x Q hu v]
    · rw [extendMatrix_zero_left x Q hv u, extendMatrix_zero_left x Q hu v]
  · have hdot : star z ⬝ᵥ ((extendMatrix x Q) *ᵥ z) =
        star (fun i ↦ z (x i)) ⬝ᵥ (Q *ᵥ (fun i ↦ z (x i))) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [sum_eq_sum_range hinj (fun u ↦ z u * ∑ v : X, extendMatrix x Q u v * z v) fun u hu ↦ by
        rw [Finset.sum_eq_zero fun v _ ↦ by rw [extendMatrix_zero_left x Q hu v, zero_mul],
          mul_zero]]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [sum_eq_sum_range hinj (fun v ↦ extendMatrix x Q (x i) v * z v) fun v hv ↦ by
        rw [extendMatrix_zero_right x Q (x i) hv, zero_mul]]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extendMatrix_apply hinj Q i j]
    rw [hdot]
    exact hQ.posSemidef.dotProduct_mulVec_nonneg _
  · by_cases hu : ∃ i : Fin n, x i = u
    · obtain ⟨i, rfl⟩ := hu
      rw [sum_eq_sum_range hinj _ fun v hv ↦ extendMatrix_zero_right x Q (x i) hv]
      simp_rw [extendMatrix_apply hinj Q i]
      exact hQ.row_sum i
    · exact Finset.sum_eq_zero fun v _ ↦ extendMatrix_zero_left x Q hu v

private lemma distortedQuad_extendMatrix {X : Type*} [Fintype X] (d : X → X → ℝ) (p C : ℝ)
    {n : ℕ} {x : Fin n → X} (hinj : Function.Injective x) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Metric.distortedQuad (Metric.semimetricDistPow d p) C (extendMatrix x Q) =
      Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q := by
  simp only [Metric.distortedQuad_def]
  congr 1
  · rw [sum_eq_sum_range hinj _ fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
      simp [extendMatrix_zero_left x Q hu v]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_sum_range hinj _ fun v hv ↦ by simp [extendMatrix_zero_right x Q (x i) hv]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [extendMatrix_apply hinj Q i j]
  · congr 1
    rw [sum_eq_sum_range hinj _ fun u hu ↦ Finset.sum_eq_zero fun v _ ↦ by
      simp [extendMatrix_zero_left x Q hu v]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_eq_sum_range hinj _ fun v hv ↦ by simp [extendMatrix_zero_right x Q (x i) hv]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [extendMatrix_apply hinj Q i j]

/-- On a finite space $X$, distorted $p$-negative type is equivalent to testing all $Q \in
\mathcal{O}_X(\mathbb{R})$ on the whole space. -/
theorem hasDistortedPNegativeType_fintype_iff {X : Type*} [Fintype X]
    (d : X → X → ℝ) (p C : ℝ) :
    HasDistortedPNegativeType d p C ↔
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q ≤ 0 := by
  classical
  refine ⟨fun h Q hQ ↦ ?_, fun h n _ x hinj Q hQ ↦ ?_⟩
  · by_cases hcard : 2 ≤ Fintype.card X
    · let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
      have hre : Metric.distortedQuad (Metric.semimetricDistPow d p) C Q =
          Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (e i) (e j)) C
            (Matrix.reindex e.symm e.symm Q) := by
        rw [Metric.distortedQuad_reindex]
        simp only [Metric.distortedQuad_def, Equiv.apply_symm_apply]
      rw [hre]
      exact h (Fintype.card X) hcard e e.injective _ (hQ.equiv_reindex e.symm)
    · have hle1 : Fintype.card X ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hcard)
      have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hle1
      have hQ0 : Q = 0 := by
        ext u v
        have hrow := hQ.row_sum u
        have hsing : ∑ w : X, Q u w = Q u u :=
          Finset.sum_eq_single u (fun w _ hwu ↦ absurd (Subsingleton.elim w u) hwu)
            (fun hu ↦ absurd (Finset.mem_univ u) hu)
        rw [hsing] at hrow
        rw [Subsingleton.elim v u]
        exact hrow
      simp [hQ0, Metric.distortedQuad_zero]
  · rw [← distortedQuad_extendMatrix d p C hinj Q]
    exact h (extendMatrix x Q) (extendMatrix_isCenteredPosSemidef hinj hQ)

/-- On a finite space $X$, strict distorted $p$-negative type is equivalent to strict negativity
of $\mathrm{distortedQuad}(d^p, C, Q)$ for all nonzero $Q \in \mathcal{O}_X(\mathbb{R})$. -/
theorem hasStrictDistortedPNegativeType_fintype_iff {X : Type*} [Fintype X]
    (d : X → X → ℝ) (p C : ℝ) :
    HasStrictDistortedPNegativeType d p C ↔
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef → Q ≠ 0 →
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q < 0 := by
  classical
  refine ⟨fun h Q hQ hQ_ne ↦ ?_, fun h n _ x hinj Q hQ hQ_ne ↦ ?_⟩
  · by_cases hcard : 2 ≤ Fintype.card X
    · let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
      have hre : Metric.distortedQuad (Metric.semimetricDistPow d p) C Q =
          Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (e i) (e j)) C
            (Matrix.reindex e.symm e.symm Q) := by
        rw [Metric.distortedQuad_reindex]
        simp only [Metric.distortedQuad_def, Equiv.apply_symm_apply]
      have hQre_ne : Matrix.reindex e.symm e.symm Q ≠ 0 := by
        intro h0
        apply hQ_ne
        ext u v
        have := congr_fun (congr_fun h0 (e.symm u)) (e.symm v)
        simpa using this
      rw [hre]
      exact h (Fintype.card X) hcard e e.injective _ (hQ.equiv_reindex e.symm) hQre_ne
    · have hle1 : Fintype.card X ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hcard)
      have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp hle1
      exfalso
      apply hQ_ne
      ext u v
      have hrow := hQ.row_sum u
      have hsing : ∑ w : X, Q u w = Q u u :=
        Finset.sum_eq_single u (fun w _ hwu ↦ absurd (Subsingleton.elim w u) hwu)
          (fun hu ↦ absurd (Finset.mem_univ u) hu)
      rw [hsing] at hrow
      rw [Subsingleton.elim v u]
      exact hrow
  · have hQext_ne : extendMatrix x Q ≠ 0 := by
      intro h0
      apply hQ_ne
      ext i j
      have := congr_fun (congr_fun h0 (x i)) (x j)
      rwa [extendMatrix_apply hinj Q i j, Matrix.zero_apply] at this
    rw [← distortedQuad_extendMatrix d p C hinj Q]
    exact h (extendMatrix x Q) (extendMatrix_isCenteredPosSemidef hinj hQ) hQext_ne

/-- **Proposition 2.1(1) (`C=1 Equivalence`, `main.tex:152-155`).** A semimetric space $(X, d)$
has $p$-negative type if and only if it has $p$-negative type with distortion $1$. -/
theorem hasDistortedPNegativeType_one_iff {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    HasPNegativeType d p ↔ HasDistortedPNegativeType d p 1 := by
  refine ⟨fun h n hn x hinj Q hQ ↦ ?_, fun h n hn x hinj ξ hξ ↦ ?_⟩
  · obtain ⟨r, ξk, hξ_sum, _, hQ_decomp⟩ := hQ.exists_sum_vecMulVec
    rw [Metric.distortedQuad_one, hQ_decomp]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow d p (x i) (x j) *
          (∑ k : Fin r, Matrix.of (fun a b ↦ ξk k a * ξk k b)) i j) =
        ∑ k : Fin r, ∑ i : Fin n, ∑ j : Fin n,
          Metric.semimetricDistPow d p (x i) (x j) * ξk k i * ξk k j := by
      simp only [Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin r,
          Metric.semimetricDistPow d p (x i) (x j) * (ξk k i * ξk k j)) =
          ∑ i : Fin n, ∑ k : Fin r, ∑ j : Fin n,
            Metric.semimetricDistPow d p (x i) (x j) * (ξk k i * ξk k j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact Finset.sum_nonpos fun k _ ↦ h n hn x hinj (ξk k) (hξ_sum k)
  · let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ξ i * ξ j
    have hle := h n hn x hinj Q (Matrix.IsCenteredPosSemidef.of_vecMulVec hξ)
    rwa [Metric.distortedQuad_one_vecMulVec] at hle

/-- **Proposition 2.1(2) (`C=1 Equivalence`, `main.tex:156`).** A semimetric space $(X, d)$
has strict $p$-negative type if and only if it has strict $p$-negative type with distortion $1$. -/
theorem hasStrictDistortedPNegativeType_one_iff {X : Type*} (d : X → X → ℝ) (p : ℝ) :
    HasStrictPNegativeType d p ↔ HasStrictDistortedPNegativeType d p 1 := by
  refine ⟨fun h n hn x hinj Q hQ hQ_ne ↦ ?_, fun h n hn x hinj ξ hξ hξ_ne ↦ ?_⟩
  · obtain ⟨r, ξk, hξ_sum, hξ_ne, hQ_decomp⟩ := hQ.exists_sum_vecMulVec_of_ne_zero hQ_ne
    rw [Metric.distortedQuad_one, hQ_decomp]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow d p (x i) (x j) *
          (∑ k : Fin (r + 1), Matrix.of (fun a b ↦ ξk k a * ξk k b)) i j) =
        ∑ k : Fin (r + 1), ∑ i : Fin n, ∑ j : Fin n,
          Metric.semimetricDistPow d p (x i) (x j) * ξk k i * ξk k j := by
      simp only [Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (r + 1),
          Metric.semimetricDistPow d p (x i) (x j) * (ξk k i * ξk k j)) =
          ∑ i : Fin n, ∑ k : Fin (r + 1), ∑ j : Fin n,
            Metric.semimetricDistPow d p (x i) (x j) * (ξk k i * ξk k j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    exact Finset.sum_neg_iff_of_nonpos
      (fun k _ ↦ (h n hn x hinj (ξk k) (hξ_sum k) (hξ_ne k)).le)
      |>.mpr ⟨0, Finset.mem_univ 0, h n hn x hinj (ξk 0) (hξ_sum 0) (hξ_ne 0)⟩
  · let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ξ i * ξ j
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hξ_ne
      ext i
      have hii := congr_fun (congr_fun h0 i) i
      simp only [Q, Matrix.of_apply, Matrix.zero_apply, mul_self_eq_zero] at hii
      exact hii
    have hlt := h n hn x hinj Q (Matrix.IsCenteredPosSemidef.of_vecMulVec hξ) hQ_ne
    rwa [Metric.distortedQuad_one_vecMulVec] at hlt

/-- **Proposition 2.2 (`Local Property`, `main.tex:177-179`).** A semimetric space $(X, d)$
embeds in a Hilbert space with distortion at most $C \ge 1$ if and only if every finite subset
$Y \subseteq X$ embeds in Euclidean space with distortion at most $C$. -/
theorem exists_hilbert_distortion_iff_forall_finset {X : Type u}
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {C : ℝ} (hC : 1 ≤ C) :
    (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), HasDistortionAtMost d dist C Φ) ↔
      ∀ s : Finset X, ∃ φ : s → EuclideanSpace ℝ (Fin s.card),
        HasDistortionAtMost (fun a b : s ↦ d a.1 b.1) dist C φ :=
  hd.exists_hilbert_hasSemimetricDistortion_iff_forall_finset hC

/-- **Theorem 2.3 (`Infinte Distorted Embedding Theorem`, `main.tex:183-185`).** For a semimetric
space $(X, d)$, $0 < p < \infty$, and $1 \le C < \infty$, $(X, d)$ has $p$-negative type with
distortion $C$ if and only if $(X, d^{p/2})$ embeds in a Hilbert space with distortion at most
$C$. -/
theorem hasDistortedPNegativeType_iff_exists_hilbert_embedding {X : Type u}
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p C : ℝ} (_ : 0 < p) (hC : 1 ≤ C) :
    HasDistortedPNegativeType d p C ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (Φ : X → H), HasDistortionAtMost (Metric.semimetricDistPow d (p / 2)) dist C Φ := by
  unfold HasDistortionAtMost
  have hdp : Metric.IsSemimetric (Metric.semimetricDistPow d (p / 2)) :=
    hd.semimetricDistPow (p / 2)
  rw [hdp.exists_hilbert_hasSemimetricDistortion_iff_forall_finset hC]
  refine ⟨fun hdist s ↦ ?_, fun hfin n _ x hinj Q hQ ↦ ?_⟩
  · have hdp_s : Metric.IsSemimetric (fun a b : s ↦ Metric.semimetricDistPow d (p / 2) a.1 b.1) :=
      Metric.isSemimetric_iff.mpr
        ⟨fun a b ↦ hdp.nonneg a.1 b.1,
         fun a b ↦ ⟨fun h0 ↦ Subtype.ext
           (((Metric.isSemimetric_iff.mp hdp).2.1 a.1 b.1).mp h0), fun h ↦ by rw [h, hdp.self]⟩,
         fun a b ↦ hdp.comm a.1 b.1⟩
    have hquad : ∀ Q : Matrix s s ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun a b : s ↦ Metric.semimetricDistPow d (p / 2) a.1 b.1 ^ 2)
          C Q ≤ 0 := by
      intro Q hQ
      have hpow : (fun a b : s ↦ Metric.semimetricDistPow d (p / 2) a.1 b.1 ^ 2) =
          Metric.semimetricDistPow (fun a b : s ↦ d a.1 b.1) p := by
        ext a b
        rw [Metric.semimetricDistPow_div_two_sq p (hd.nonneg a.1 b.1)]
        simp only [Metric.semimetricDistPow_def]
      rw [hpow]
      have hsub_dist : HasDistortedPNegativeType (fun a b : s ↦ d a.1 b.1) p C := by
        intro m hm y hy Q' hQ'
        have hle := hdist m hm (fun i ↦ (y i).1) (Subtype.val_injective.comp hy) Q' hQ'
        convert hle using 2
        simp only [Metric.semimetricDistPow_def]
      exact (hasDistortedPNegativeType_fintype_iff (fun a b : s ↦ d a.1 b.1) p C).mp
        hsub_dist Q hQ
    obtain ⟨φ, hφ⟩ :=
      (hdp_s.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC).mpr hquad
    let ec : Fin (Fintype.card s) ≃ Fin s.card := finCongr (Fintype.card_coe s)
    let φ' : s → EuclideanSpace ℝ (Fin s.card) := fun a ↦
      WithLp.toLp 2 fun k ↦ (φ a).ofLp (ec.symm k)
    refine ⟨φ', Metric.hasSemimetricDistortion_iff.mpr ?_⟩
    obtain ⟨r, hr, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hφ
    refine ⟨r, hr, fun a b ↦ ?_⟩
    have hdist : dist (φ' a) (φ' b) = dist (φ a) (φ b) := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, ← ec.symm.sum_comp]
      rfl
    rw [hdist]
    exact hbound a b
  · classical
    let s : Finset X := Finset.univ.image x
    obtain ⟨φ, hφ⟩ := hfin s
    let e : Fin n ≃ s := finsetRangeEquiv hinj
    have hcard_eq : s.card = Fintype.card (Fin n) :=
      Finset.card_image_of_injective Finset.univ hinj
    let ec : Fin s.card ≃ Fin (Fintype.card (Fin n)) := finCongr hcard_eq
    let Φ : Fin n → EuclideanSpace ℝ (Fin (Fintype.card (Fin n))) := fun i ↦
      WithLp.toLp 2 fun k ↦ (φ (e i)).ofLp (ec.symm k)
    have hdp_n : Metric.IsSemimetric
        (fun i j : Fin n ↦ Metric.semimetricDistPow d (p / 2) (x i) (x j)) :=
      Metric.isSemimetric_iff.mpr
        ⟨fun i j ↦ hdp.nonneg (x i) (x j),
         fun i j ↦ ⟨fun h0 ↦ hinj (((Metric.isSemimetric_iff.mp hdp).2.1 (x i) (x j)).mp h0),
           fun h ↦ by rw [h, hdp.self]⟩,
         fun i j ↦ hdp.comm (x i) (x j)⟩
    have hΦ : Metric.HasSemimetricDistortion
        (fun i j : Fin n ↦ Metric.semimetricDistPow d (p / 2) (x i) (x j)) dist C Φ := by
      obtain ⟨r, hr, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hφ
      refine Metric.hasSemimetricDistortion_iff.mpr ⟨r, hr, fun i j ↦ ?_⟩
      have hdist : dist (Φ i) (Φ j) = dist (φ (e i)) (φ (e j)) := by
        refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, ← ec.symm.sum_comp]
        rfl
      rw [hdist]
      exact hbound (e i) (e j)
    have hquad :=
      (hdp_n.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC).mp
        ⟨Φ, hΦ⟩ Q hQ
    have hpow : (fun i j : Fin n ↦ Metric.semimetricDistPow d (p / 2) (x i) (x j) ^ 2) =
        (fun i j : Fin n ↦ Metric.semimetricDistPow d p (x i) (x j)) := by
      ext i j
      exact Metric.semimetricDistPow_div_two_sq p (hd.nonneg (x i) (x j))
    rwa [hpow] at hquad

/-- **Theorem 2.4 (`Finite Distorted Embedding Theorem`, `main.tex:189-199`).** For a finite
semimetric space $(X, d)$, $0 \le p < \infty$, and $1 \le C < \infty$, the following are
pairwise equivalent:
1. $X$ has $p$-negative type with distortion $C$;
2. $(X, d^{p/2})$ embeds in $\mathbb{R}^{|X|}$ with distortion at most $C$;
3. $\mathrm{distortedQuad}(d^p, C, Q) \le 0$ for all $Q \in \mathcal{O}_X(\mathbb{R})$. -/
theorem finite_distorted_embedding_tfae {X : Type*} [Fintype X]
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p C : ℝ} (_ : 0 ≤ p) (hC : 1 ≤ C) :
    List.TFAE [
      HasDistortedPNegativeType d p C,
      ∃ Φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
        HasDistortionAtMost (Metric.semimetricDistPow d (p / 2)) dist C Φ,
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q ≤ 0
    ] := by
  have h13 : HasDistortedPNegativeType d p C ↔
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q ≤ 0 :=
    hasDistortedPNegativeType_fintype_iff d p C
  have h23 : (∃ Φ : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
      HasDistortionAtMost (Metric.semimetricDistPow d (p / 2)) dist C Φ) ↔
      ∀ Q : Matrix X X ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (Metric.semimetricDistPow d p) C Q ≤ 0 := by
    unfold HasDistortionAtMost
    have hdp := hd.semimetricDistPow (p / 2)
    rw [hdp.exists_euclidean_hasSemimetricDistortion_iff_forall_centeredPosSemidef hC]
    have hpow : (fun i j : X ↦ Metric.semimetricDistPow d (p / 2) i j ^ 2) =
        Metric.semimetricDistPow d p := by
      ext i j
      exact Metric.semimetricDistPow_div_two_sq p (hd.nonneg i j)
    rw [hpow]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- **Corollary 2.5 (`Euclidean Distortion Formula`, `main.tex:203-207`, sharp form).** For a
finite semimetric space $(X, d)$ with $|X| \ge 2$ and $0 < p < \infty$,
$c_2(X, d^{p/2})^2 = \max\{1, \sup_{Q \in \mathcal{O}_X^1(\mathbb{R})} \rho_{d^{p/2}}(Q)\}$. -/
theorem euclideanDistortion_distPow_sq_eq_max_one_sSup {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {d : X → X → ℝ} (hd : Metric.IsSemimetric d) (p : ℝ) :
    (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal ^ 2 =
      max 1 (sSup (Matrix.llrRatio (Metric.semimetricDistPow d (p / 2)) ''
        Matrix.centeredPosSemidefUnit X)) :=
  (hd.semimetricDistPow (p / 2)).toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard

/-- **Corollary 2.5 (`Euclidean Distortion Formula`, `main.tex:203-207`, non-strict regime).**
When $(X, d)$ has $|X| \ge 2$ and does not have strict $p$-negative type,
$c_2(X, d^{p/2})^2 = \sup_{Q \in \mathcal{O}_X^1(\mathbb{R})} \rho_{d^{p/2}}(Q)$. -/
theorem euclideanDistortion_distPow_sq_eq_sSup_of_not_strict {X : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p : ℝ}
    (hnot : ¬ HasStrictPNegativeType d p) :
    (euclideanDistortion (Metric.semimetricDistPow d (p / 2))).toReal ^ 2 =
      sSup (Matrix.llrRatio (Metric.semimetricDistPow d (p / 2)) ''
        Matrix.centeredPosSemidefUnit X) := by
  have hnot2 : ¬ Metric.IsSemimetricStrictPNegativeType (Metric.semimetricDistPow d (p / 2)) 2 := by
    intro h2
    apply hnot
    rw [hasStrictPNegativeType_iff_isSemimetricStrictPNegativeType]
    rw [Metric.isSemimetricStrictPNegativeType_iff] at h2 ⊢
    intro s ξ hξ hξ_ne
    have hlt := h2 s ξ hξ hξ_ne
    rw [Metric.inner_semimetricPDistLin_self] at hlt ⊢
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_).trans_lt hlt
    rw [Metric.semimetricDistPow_of_pos two_pos, Real.rpow_two,
      Metric.semimetricDistPow_div_two_sq p (hd.nonneg a.1 b.1)]
    simp only [Metric.semimetricDistPow_def]
  exact ((hd.semimetricDistPow (p / 2)).toReal_infEuclideanDistortion_sq_eq_sSup_of_not_strictTwoNeg
    hcard hnot2).2

/-- **Proposition 2.6 (`C Nesting`, `main.tex:211-213`).** If $0 < p < \infty$,
$1 \le C_1 < C_2 < \infty$, and $(X, d)$ has $p$-negative type with distortion $C_1$, then
$(X, d)$ has strict $p$-negative type with distortion $C_2$. -/
theorem HasDistortedPNegativeType.strict_of_lt_distortion {X : Type*}
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {p C₁ C₂ : ℝ}
    (_ : 0 < p) (hC₁ : 1 ≤ C₁) (hC₁₂ : C₁ < C₂)
    (h : HasDistortedPNegativeType d p C₁) :
    HasStrictDistortedPNegativeType d p C₂ := by
  intro n hn x hinj Q hQ hQ_ne
  have hdp : Metric.IsSemimetric (fun i j : Fin n ↦ Metric.semimetricDistPow d p (x i) (x j)) :=
    Metric.isSemimetric_iff.mpr
      ⟨fun i j ↦ (hd.semimetricDistPow p).nonneg (x i) (x j),
       fun i j ↦ ⟨fun h0 ↦ hinj (((Metric.isSemimetric_iff.mp (hd.semimetricDistPow p)).2.1
         (x i) (x j)).mp h0), fun h ↦ by rw [h, (hd.semimetricDistPow p).self]⟩,
       fun i j ↦ (hd.semimetricDistPow p).comm (x i) (x j)⟩
  have hstrict := Metric.distortedQuad_strict_mono
    (fun i j hij ↦ hdp.pos_of_ne hij) (zero_le_one.trans hC₁) hC₁₂ hQ hQ_ne
  exact hstrict.trans_le (h n hn x hinj Q hQ)

private lemma hilbert_hasPNegativeType_two (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : HasPNegativeType (dist : H → H → ℝ) 2 := by
  intro n _ x _ ξ hξ
  have hquad : (∑ i : Fin n, ∑ j : Fin n,
      Metric.semimetricDistPow (dist : H → H → ℝ) 2 (x i) (x j) * ξ i * ξ j) =
      -2 * ‖∑ i : Fin n, ξ i • x i‖ ^ 2 := by
    have hterm (i j : Fin n) :
        Metric.semimetricDistPow (dist : H → H → ℝ) 2 (x i) (x j) * ξ i * ξ j =
          ‖x i‖ ^ 2 * ξ i * ξ j + ξ i * (‖x j‖ ^ 2 * ξ j) -
            2 * ⟪ξ i • x i, ξ j • x j⟫_ℝ := by
      rw [Metric.semimetricDistPow_of_pos two_pos, Real.rpow_two, dist_eq_norm,
        ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2 * ξ i * ξ j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.mul_sum, hξ, mul_zero]
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ξ i * (‖x j‖ ^ 2 * ξ j)) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hξ, zero_mul]
    rw [h1, h2, zero_add, zero_sub, ← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, ← Finset.mul_sum]
    ring
  rw [hquad]
  nlinarith [sq_nonneg ‖∑ i : Fin n, ξ i • x i‖]

/-- **Theorem 2.7 (`Strict Nesting`, `main.tex:229-231`).** If $0 < q < p < \infty$,
$1 \le C < \infty$, and $(X, d)$ has $p$-negative type with distortion $C$, then $(X, d)$ has
strict $q$-negative type with distortion $C^{q/p}$. -/
theorem HasDistortedPNegativeType.strict_of_lt_exponent {X : Type u}
    {d : X → X → ℝ} (hd : Metric.IsSemimetric d) {q p C : ℝ}
    (hq : 0 < q) (hqp : q < p) (hC : 1 ≤ C)
    (h : HasDistortedPNegativeType d p C) :
    HasStrictDistortedPNegativeType d q (C ^ (q / p)) := by
  have hp : 0 < p := hq.trans hqp
  obtain ⟨H, _, _, _, Φ, hΦ⟩ :=
    (hasDistortedPNegativeType_iff_exists_hilbert_embedding hd hp hC).mp h
  obtain ⟨s, hs, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hΦ
  let ψ : X → H := fun x ↦ s⁻¹ • Φ x
  have hψ : ∀ x y : X,
      Metric.semimetricDistPow d (p / 2) x y ≤ dist (ψ x) (ψ y) ∧
        dist (ψ x) (ψ y) ≤ C * Metric.semimetricDistPow d (p / 2) x y := by
    intro x y
    have hdist : dist (ψ x) (ψ y) = s⁻¹ * dist (Φ x) (Φ y) := by
      simp only [ψ, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs)]
    rw [hdist]
    obtain ⟨hlb, hub⟩ := hbound x y
    exact ⟨by calc Metric.semimetricDistPow d (p / 2) x y
          = s⁻¹ * (s * Metric.semimetricDistPow d (p / 2) x y) := by field_simp [hs.ne']
        _ ≤ s⁻¹ * dist (Φ x) (Φ y) := mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hs.le),
      by calc s⁻¹ * dist (Φ x) (Φ y)
          ≤ s⁻¹ * (s * C * Metric.semimetricDistPow d (p / 2) x y) :=
            mul_le_mul_of_nonneg_left hub (inv_nonneg.mpr hs.le)
        _ = C * Metric.semimetricDistPow d (p / 2) x y := by field_simp [hs.ne']⟩
  have hratio_pos : 0 < 2 * q / p := div_pos (mul_pos two_pos hq) hp
  have hratio_lt : 2 * q / p < 2 := (div_lt_iff₀ hp).mpr (by linarith)
  have hH_strict : HasStrictPNegativeType (dist : H → H → ℝ) (2 * q / p) :=
    basic_negative_type_strict_of_lt (Metric.isSemimetric_dist H) hratio_pos.le hratio_lt
      (hilbert_hasPNegativeType_two H)
  intro n hn x hinj Q hQ hQ_ne
  obtain ⟨r, ξk, hξ_sum, hξ_ne, hQ_decomp⟩ := hQ.exists_sum_vecMulVec_of_ne_zero hQ_ne
  have hH_quad : (∑ i : Fin n, ∑ j : Fin n,
      Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) * Q i j) < 0 := by
    rw [hQ_decomp]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) *
          (∑ k : Fin (r + 1), Matrix.of (fun a b ↦ ξk k a * ξk k b)) i j) =
        ∑ k : Fin (r + 1), ∑ i : Fin n, ∑ j : Fin n,
          Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) *
            ξk k i * ξk k j := by
      simp only [Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (r + 1),
          Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) *
            (ξk k i * ξk k j)) =
          ∑ i : Fin n, ∑ k : Fin (r + 1), ∑ j : Fin n,
            Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) *
              (ξk k i * ξk k j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    have hψ_inj : Function.Injective (ψ ∘ x) := by
      intro i j hij
      dsimp only [Function.comp_apply] at hij
      apply hinj
      have h0 : Metric.semimetricDistPow d (p / 2) (x i) (x j) ≤ 0 := by
        have := (hψ (x i) (x j)).1
        rw [hij, dist_self] at this
        exact this
      exact ((Metric.isSemimetric_iff.mp (hd.semimetricDistPow (p / 2))).2.1 (x i) (x j)).mp
        (le_antisymm h0 ((hd.semimetricDistPow (p / 2)).nonneg (x i) (x j)))
    exact Finset.sum_neg_iff_of_nonpos
      (fun k _ ↦ (hH_strict n hn (ψ ∘ x) hψ_inj (ξk k) (hξ_sum k) (hξ_ne k)).le)
      |>.mpr ⟨0, Finset.mem_univ 0, hH_strict n hn (ψ ∘ x) hψ_inj (ξk 0) (hξ_sum 0) (hξ_ne 0)⟩
  have hcomp : Metric.distortedQuad
      (fun i j ↦ Metric.semimetricDistPow d q (x i) (x j)) (C ^ (q / p)) Q ≤
      ∑ i : Fin n, ∑ j : Fin n,
        Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p) (ψ (x i)) (ψ (x j)) * Q i j := by
    rw [Metric.distortedQuad_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hd.self, dist_self]
    · have hdx : 0 < d (x i) (x j) := hd.pos_of_ne (fun h ↦ hij (hinj h))
      have hdp2 : Metric.semimetricDistPow d (p / 2) (x i) (x j) = d (x i) (x j) ^ (p / 2) :=
        Metric.semimetricDistPow_of_ne_zero hdx.ne'
      have hdq : Metric.semimetricDistPow d q (x i) (x j) = d (x i) (x j) ^ q :=
        Metric.semimetricDistPow_of_ne_zero hdx.ne'
      obtain ⟨hlb, hub⟩ := hψ (x i) (x j)
      rw [hdp2] at hlb hub
      have hψ_pos : 0 < dist (ψ (x i)) (ψ (x j)) :=
        (Real.rpow_pos_of_pos hdx (p / 2)).trans_le hlb
      have hψ_pow : Metric.semimetricDistPow (dist : H → H → ℝ) (2 * q / p)
          (ψ (x i)) (ψ (x j)) = dist (ψ (x i)) (ψ (x j)) ^ (2 * q / p) :=
        Metric.semimetricDistPow_of_ne_zero hψ_pos.ne'
      have hlb_q : d (x i) (x j) ^ q ≤ dist (ψ (x i)) (ψ (x j)) ^ (2 * q / p) := by
        calc d (x i) (x j) ^ q
            = (d (x i) (x j) ^ (p / 2)) ^ (2 * q / p) := by
              rw [← Real.rpow_mul hdx.le]
              congr 1; field_simp [hp.ne']
          _ ≤ dist (ψ (x i)) (ψ (x j)) ^ (2 * q / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hdx.le _) hlb hratio_pos.le
      have hub_q : dist (ψ (x i)) (ψ (x j)) ^ (2 * q / p) ≤
          (C ^ (q / p)) ^ 2 * d (x i) (x j) ^ q := by
        calc dist (ψ (x i)) (ψ (x j)) ^ (2 * q / p)
            ≤ (C * d (x i) (x j) ^ (p / 2)) ^ (2 * q / p) :=
              Real.rpow_le_rpow dist_nonneg hub hratio_pos.le
          _ = C ^ (2 * q / p) * (d (x i) (x j) ^ (p / 2)) ^ (2 * q / p) :=
              Real.mul_rpow (zero_le_one.trans hC) (Real.rpow_nonneg hdx.le _)
          _ = (C ^ (q / p)) ^ 2 * d (x i) (x j) ^ q := by
              rw [← Real.rpow_mul hdx.le, ← Real.rpow_two (C ^ (q / p)),
                ← Real.rpow_mul (zero_le_one.trans hC)]
              congr 1
              · field_simp [hp.ne']
              · field_simp [hp.ne']
      rw [hdq, hψ_pow]
      rcases lt_trichotomy (Q i j) 0 with hneg | hzero | hpos
      · have hnotpos : ¬ 0 < Q i j := not_lt.mpr hneg.le
        simp only [hneg, hnotpos, ↓reduceIte, zero_add]
        have hmul := mul_le_mul_of_nonpos_right hub_q hneg.le
        linarith
      · simp [hzero]
      · have hnotneg : ¬ Q i j < 0 := not_lt.mpr hpos.le
        simp only [hpos, hnotneg, ↓reduceIte, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right hlb_q hpos.le
  exact hcomp.trans_lt hH_quad

/-- **Definition 3.1 (`Poly Eq Def`, `main.tex:251-256`).** A tuple $(n, x, Q)$ with $n \ge 2$,
distinct $x_1, \dots, x_n \in X$, and $Q \in \mathcal{O}_n(\mathbb{R})$ forms a *$p$-polygonal
equality with distortion $C$* in $(X, d)$ if $\mathrm{distortedQuad}(d(x_\cdot, x_\cdot)^p, C, Q)
= 0$. -/
def IsDistortedPolygonalEquality {X : Type*} (d : X → X → ℝ) (p C : ℝ)
    {n : ℕ} (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  2 ≤ n ∧ Function.Injective x ∧ Q.IsCenteredPosSemidef ∧
    Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q = 0

theorem isDistortedPolygonalEquality_iff {X : Type*} (d : X → X → ℝ) (p C : ℝ)
    {n : ℕ} (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsDistortedPolygonalEquality d p C x Q ↔
      2 ≤ n ∧ Function.Injective x ∧ Q.IsCenteredPosSemidef ∧
        Metric.distortedQuad (fun i j ↦ Metric.semimetricDistPow d p (x i) (x j)) C Q = 0 :=
  Iff.rfl

/-- **Definition 3.1 (`Poly Eq Def`, `main.tex:255`, non-triviality).** A distorted polygonal
equality is *non-trivial* if $Q \neq 0$. -/
def IsNonTrivialDistortedPolygonalEquality {X : Type*} (d : X → X → ℝ) (p C : ℝ)
    {n : ℕ} (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsDistortedPolygonalEquality d p C x Q ∧ Q ≠ 0

theorem isNonTrivialDistortedPolygonalEquality_iff {X : Type*} (d : X → X → ℝ) (p C : ℝ)
    {n : ℕ} (x : Fin n → X) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsNonTrivialDistortedPolygonalEquality d p C x Q ↔
      IsDistortedPolygonalEquality d p C x Q ∧ Q ≠ 0 :=
  Iff.rfl

/-- **Definition 3.1 (`Poly Eq Def`, `main.tex:255-256`, rank).** The rank of a distorted
polygonal equality witnessed by $Q$ is $\mathrm{rank}(Q)$. -/
noncomputable def polygonalEqualityRank {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  Q.rank

end NegativeTypeAndDistortion

end Papers.arxiv_2309_16070

end
