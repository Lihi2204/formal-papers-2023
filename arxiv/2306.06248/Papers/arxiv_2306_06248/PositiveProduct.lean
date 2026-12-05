module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06248.Applications

/-!
# Semiprime $f$-Algebra Structure on $X^u$ and Positive-Cone Multiplication on $(X^s)_+$

Formalization of the multiplicative structure on $X^u \cong C^\infty(K)$ and on the positive cone
$(X^s)_+$ from the closing paragraph of Section 4 of Polavarapu–Troitsky (*A representation of
sup-completion*, `arXiv:2306.06248`), proved under standard Lean axioms:

1. **Semiprime $f$-algebra structure on $C^\infty(K)$ with weak unit $e \mapsto \mathbf{1}$**:
   `CInfty.instIsSemiprimeFAlgebra` upgrades `CInfty K` to a commutative reduced semiprime
   $f$-algebra (`VectorLattice.IsSemiprimeFAlgebra`), and
   `exists_semiprimeFAlgebra_rep_of_isWeakUnit` represents any Dedekind complete vector lattice `X`
   with weak unit `e` in `CInfty K` with `ρ e = 1` (`main.tex`, lines 668–672).
2. **Open-dense product on nonnegative extended-real continuous functions**: `denseMul` extends
   `t ↦ u t * v t` (with `0 * ⊤ = 0`) uniquely from the open dense locus `nonnegMulLocus u v`
   (`existsUnique_mul_of_dense`, `denseMul_eq_iff`).
3. **Product on $(X^s)_+$ (`FuncSupCompletion.nonnegMul` and `FuncSupCompletion.NonnegCone`)**:
   characterization `uv = w ↔ ∃ U, IsOpen U ∧ Dense U ∧ ∀ t ∈ U, u t * v t = w t`
   (`FuncSupCompletion.nonnegMul_eq_iff`), compatibility with `(CInfty K)₊`
   (`FuncSupCompletion.ofCInftyNonneg_mul`), unit `ρ e = 1`, distributivity, associativity,
   commutativity, order monotonicity, disjointness preservation, and `CommSemiring` structure on
   `FuncSupCompletion.NonnegCone ρ` (`main.tex`, lines 672–676).
4. **Agreement with Azouzi–Nasri's product (`[Azouzi:22, Sec. 3.2]`)**:
   `FuncSupCompletion.nonnegMul` equals the supremum in `FuncSupCompletion ρ` of truncation
   products `(u ∧ n 1)(v ∧ n 1)` and of all minorant products `f * g` with `f, g ∈ (CInfty K)₊`
   (`FuncSupCompletion.isLUB_nonnegMul_trunc`, `FuncSupCompletion.isLUB_nonnegMul_cInfty`,
   `FuncSupCompletion.isLUB_nonnegMul_of_unit_eq_one`, `main.tex`, lines 676–679).
5. **Non-vacuity on `C(StoneSpectrum (Set ℕ), ℝ)`**: concrete separation `X ⊊ X^u ⊊ X^s` and
   explicit verification of `0 · ∞ = 0` and Theorem 9 (`\label{P-lambda}`).

## Main declarations

- `Papers.«arxiv-2306.06248».CInfty.instIsSemiprimeFAlgebra`,
  `Papers.«arxiv-2306.06248».exists_semiprimeFAlgebra_rep_of_isWeakUnit`
- `Papers.«arxiv-2306.06248».nonnegMulLocus`,
  `Papers.«arxiv-2306.06248».denseMul`,
  `Papers.«arxiv-2306.06248».existsUnique_mul_of_dense`,
  `Papers.«arxiv-2306.06248».denseMul_eq_iff`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.nonnegMul`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.nonnegMul_eq_iff`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.ofCInftyNonneg_mul`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.NonnegCone`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.NonnegCone.instCommSemiring`
- `Papers.«arxiv-2306.06248».FuncSupCompletion.isLUB_nonnegMul_trunc`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isLUB_nonnegMul_cInfty`,
  `Papers.«arxiv-2306.06248».FuncSupCompletion.isLUB_nonnegMul_of_unit_eq_one`
- `Papers.«arxiv-2306.06248».exists_cInfty_not_mem_range_ofX_stoneNat`,
  `Papers.«arxiv-2306.06248».exists_nonneg_not_mem_cInfty_and_zero_mul_top_stoneNat`

## Source correspondence

- Section 4 (`main.tex`, lines 668–679):
  semiprime $f$-algebra structure on $X^u \cong C^\infty(K)$ with multiplicative unit $e = \one$,
  positive-cone product on $(X^s)_+$ via open-dense agreement with $0 \cdot \infty = 0$, and
  equivalence with `[Azouzi:22, Sec. 3.2]`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set TopologicalSpace VectorLattice
open scoped NNReal Topology Papers.arxiv_2306_06248

universe u

/-! ### 1. Semiprime $f$-Algebra Structure on $C^\infty(K)$ with Weak Unit $e \mapsto \mathbf{1}$ -/

section CInftySemiprimeFAlgebra

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

omit [CompactSpace K] [T2Space K] [ExtremallyDisconnected K] in
/-- The multiplicative identity `1 : CInfty K` is nonnegative. -/
lemma CInfty.zero_le_one : (0 : CInfty K) ≤ 1 := fun _ ↦ _root_.zero_le_one

/-- Every unital Archimedean $f$-algebra $C^\infty(K)$ is semiprime (`x * x = 0 → x = 0`). -/
noncomputable instance CInfty.instIsSemiprimeFAlgebra :
    VectorLattice.IsSemiprimeFAlgebra (CInfty K) :=
  VectorLattice.IsFAlgebra.toIsSemiprimeFAlgebra_of_ring

/-- In $C^\infty(K)$, `f ≤ g` is equivalent to `f * f ≤ g * g` for nonnegative `f, g`
(Zaanen–Beukers–Huijsmans). -/
theorem CInfty.le_iff_mul_self_le {f g : CInfty K} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ≤ g ↔ f * f ≤ g * g :=
  VectorLattice.le_iff_mul_self_le hf hg

/-- Weak-unit $f$-algebra representation (`main.tex`, lines 668–672): for any Dedekind complete
real vector lattice `X` and weak order unit `e : X`, there exist an extremally disconnected
compact Hausdorff space `K` and an order-dense Riesz representation `ρ : OrderDenseRieszRep K X`
into the semiprime $f$-algebra `CInfty K` mapping `e` to the multiplicative unit `1 : CInfty K`. -/
theorem exists_semiprimeFAlgebra_rep_of_isWeakUnit {X : Type u}
    [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
    [Module ℝ X] [IsOrderedModule ℝ X] {e : X} (he : IsWeakUnit e) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : ExtremallyDisconnected K) (ρ : OrderDenseRieszRep K X),
      VectorLattice.IsSemiprimeFAlgebra (CInfty K) ∧ ρ e = 1 :=
  let _ : IsArchimedeanLatticeGroup X :=
    isArchimedeanLatticeGroup_of_conditionallyCompleteLattice X
  ⟨MaedaOgasawaraSpace X, inferInstance, inferInstance, inferInstance, inferInstance,
    maedaOgasawaraRepOfWeakUnit he, CInfty.instIsSemiprimeFAlgebra,
    maedaOgasawaraRepOfWeakUnit_unit he⟩

end CInftySemiprimeFAlgebra

/-! ### 2. Open-Dense Product on Nonnegative Continuous Extended-Real Functions -/

section NonnegERealArithmetic

private lemma ereal_nonneg_mul_pos {a b : EReal} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [EReal.top_mul_of_pos hb]
  · rcases eq_or_ne b ⊤ with rfl | hb_top
    · simp [EReal.mul_top_of_pos ha]
    · lift a to ℝ using ⟨ha_top, ((EReal.bot_lt_coe 0).trans ha).ne'⟩ with ra
      lift b to ℝ using ⟨hb_top, ((EReal.bot_lt_coe 0).trans hb).ne'⟩ with rb
      rw [← EReal.coe_mul]
      exact EReal.coe_pos.mpr (mul_pos (EReal.coe_pos.mp ha) (EReal.coe_pos.mp hb))

private lemma ereal_nonneg_mul_assoc {a b c : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a * b) * c = a * (b * c) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rw [EReal.top_mul_of_pos hb_pos, EReal.top_mul_of_pos hc_pos,
      EReal.top_mul_of_pos (ereal_nonneg_mul_pos hb_pos hc_pos)]
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · rw [EReal.mul_top_of_pos ha_pos, EReal.top_mul_of_pos hc_pos]
    exact (EReal.mul_top_of_pos ha_pos).symm
  rcases eq_or_ne c ⊤ with rfl | hc_top
  · rw [EReal.mul_top_of_pos (ereal_nonneg_mul_pos ha_pos hb_pos),
      EReal.mul_top_of_pos hb_pos, EReal.mul_top_of_pos ha_pos]
  lift a to ℝ using ⟨ha_top, ((EReal.bot_lt_coe 0).trans ha_pos).ne'⟩ with ra
  lift b to ℝ using ⟨hb_top, ((EReal.bot_lt_coe 0).trans hb_pos).ne'⟩ with rb
  lift c to ℝ using ⟨hc_top, ((EReal.bot_lt_coe 0).trans hc_pos).ne'⟩ with rc
  simp only [← EReal.coe_mul, mul_assoc]

private lemma ereal_nonneg_left_distrib {a b c : EReal} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * (b + c) = a * b + a * c := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hbc_pos : 0 < b + c := hb_pos.trans_le (le_add_of_nonneg_right hc)
      have htc_bot : (⊤ : EReal) * c ≠ ⊥ :=
        ((EReal.bot_lt_coe 0).trans_le (EReal.mul_nonneg le_top hc)).ne'
      rw [EReal.top_mul_of_pos hbc_pos, EReal.top_mul_of_pos hb_pos,
        EReal.top_add_of_ne_bot htc_bot]
  · exact EReal.left_distrib_of_nonneg_of_ne_top ha ha_top b c

private lemma ereal_nonneg_mul_le_mul {a₁ a₂ b₁ b₂ : EReal} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ * b₁ ≤ a₂ * b₂ :=
  (mul_le_mul_of_nonneg_left hb ha₁).trans (mul_le_mul_of_nonneg_right ha (hb₁.trans hb))

end NonnegERealArithmetic

section DenseMul

variable {K : Type*} [TopologicalSpace K]

/-- The open dense locus on which `t ↦ u t * v t` (with `0 * ⊤ = 0`) is locally continuous for
nonnegative extended-real continuous functions `u, v : C(K, EReal)`. -/
def nonnegMulLocus (u v : C(K, EReal)) : Set K :=
  ({t : K | u t < ⊤} ∩ {t : K | v t < ⊤}) ∪
    ({t : K | 0 < u t} ∩ {t : K | 0 < v t}) ∪
    interior {t : K | u t = 0} ∪
    interior {t : K | v t = 0}

/-- `nonnegMulLocus u v` is open in `K`. -/
theorem isOpen_nonnegMulLocus (u v : C(K, EReal)) : IsOpen (nonnegMulLocus u v) :=
  (((isOpen_Iio.preimage u.continuous).inter (isOpen_Iio.preimage v.continuous)).union
    ((isOpen_Ioi.preimage u.continuous).inter (isOpen_Ioi.preimage v.continuous))).union
    isOpen_interior |>.union isOpen_interior

/-- For nonnegative `u, v : C(K, EReal)`, `nonnegMulLocus u v` is dense in `K`. -/
theorem dense_nonnegMulLocus {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Dense (nonnegMulLocus u v) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨t₀, ht₀W⟩
  by_cases hWu : W ⊆ {t : K | u t = 0}
  · exact ⟨t₀, ht₀W, Or.inl (Or.inr (interior_maximal hWu hW ht₀W))⟩
  · obtain ⟨t₁, ht₁W, ht₁u⟩ := Set.not_subset.mp hWu
    have ht₁u_pos : 0 < u t₁ := lt_of_le_of_ne (hu t₁) (Ne.symm ht₁u)
    let W₁ : Set K := W ∩ {t : K | 0 < u t}
    have hW₁ : IsOpen W₁ := hW.inter (isOpen_Ioi.preimage u.continuous)
    have ht₁W₁ : t₁ ∈ W₁ := ⟨ht₁W, ht₁u_pos⟩
    by_cases hWv : W₁ ⊆ {t : K | v t = 0}
    · exact ⟨t₁, ht₁W, Or.inr (interior_maximal hWv hW₁ ht₁W₁)⟩
    · obtain ⟨t₂, ⟨ht₂W, ht₂u⟩, ht₂v⟩ := Set.not_subset.mp hWv
      have ht₂v_pos : 0 < v t₂ := lt_of_le_of_ne (hv t₂) (Ne.symm ht₂v)
      exact ⟨t₂, ht₂W, Or.inl (Or.inl (Or.inr ⟨ht₂u, ht₂v_pos⟩))⟩

/-- Pointwise extended-real multiplication `t ↦ u t * v t` is continuous on `nonnegMulLocus u v`
for any nonnegative `u, v : C(K, EReal)`. -/
theorem continuousOn_nonnegMulLocus {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ContinuousOn (fun t : K ↦ u t * v t) (nonnegMulLocus u v) := by
  rw [(isOpen_nonnegMulLocus u v).continuousOn_iff]
  intro t ht
  rcases ht with ((⟨hu_top, hv_top⟩ | ⟨hu_pos, hv_pos⟩) | hu_int) | hv_int
  · have hu_bot : u t ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hu t)).ne'
    have hv_bot : v t ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le (hv t)).ne'
    exact (EReal.continuousAt_mul (.inr hv_bot) (.inr hv_top.ne) (.inl hu_bot)
      (.inl hu_top.ne)).comp (u.continuous.continuousAt.prodMk_nhds v.continuous.continuousAt)
  · have hu_pos' : 0 < u t := hu_pos
    have hv_pos' : 0 < v t := hv_pos
    exact (EReal.continuousAt_mul (.inl hu_pos'.ne') (.inl hu_pos'.ne') (.inr hv_pos'.ne')
      (.inr hv_pos'.ne')).comp (u.continuous.continuousAt.prodMk_nhds v.continuous.continuousAt)
  · have hnhds : {s : K | u s = 0} ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp hu_int
    refine (continuousAt_const (y := (0 : EReal))).congr
      (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_)
    have hs0 : u s = 0 := hs
    simp [hs0]
  · have hnhds : {s : K | v s = 0} ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp hv_int
    refine (continuousAt_const (y := (0 : EReal))).congr
      (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_)
    have hs0 : v s = 0 := hs
    simp [hs0]

variable [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]

/-- Continuous product of two nonnegative extended-real continuous functions `u, v : C(K, EReal)`
on an extremally disconnected compact Hausdorff space `K`, defined by unique continuous extension
from `nonnegMulLocus u v` with `0 * ⊤ = 0`. -/
noncomputable def denseMul {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) : C(K, EReal) :=
  extendOfDense (isOpen_nonnegMulLocus u v) (dense_nonnegMulLocus hu hv)
    ⟨fun t ↦ u t * v t, (continuousOn_nonnegMulLocus hu hv).domRestrict⟩

/-- On `nonnegMulLocus u v`, `denseMul hu hv` agrees pointwise with `u t * v t`. -/
@[simp]
lemma denseMul_apply_of_mem {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) {t : K}
    (ht : t ∈ nonnegMulLocus u v) :
    denseMul hu hv t = u t * v t :=
  extendOfDense_coe (isOpen_nonnegMulLocus u v) (dense_nonnegMulLocus hu hv) _ ⟨t, ht⟩

/-- `denseMul hu hv` is everywhere nonnegative. -/
theorem denseMul_nonneg {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ denseMul hu hv := fun t ↦
  closure_minimal
    (fun s hs ↦ by
      change (0 : EReal) ≤ denseMul hu hv s
      rw [denseMul_apply_of_mem hu hv hs]
      exact EReal.mul_nonneg (hu s) (hv s))
    (isClosed_Ici.preimage (denseMul hu hv).continuous) (dense_nonnegMulLocus hu hv t)

/-- Existence and uniqueness of a continuous function `w : C(K, EReal)` agreeing with
`u t * v t` (with `0 * ⊤ = 0`) on an open dense subset of `K`. -/
theorem existsUnique_mul_of_dense {u v : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃! w : C(K, EReal), ∃ U : Set K, IsOpen U ∧ Dense U ∧ ∀ t ∈ U, u t * v t = w t := by
  refine ⟨denseMul hu hv,
    ⟨nonnegMulLocus u v, isOpen_nonnegMulLocus u v, dense_nonnegMulLocus hu hv,
      fun _ ht ↦ (denseMul_apply_of_mem hu hv ht).symm⟩, ?_⟩
  rintro w ⟨U, hUo, hUd, hUw⟩
  apply DFunLike.coe_injective
  refine Continuous.ext_on (hUd.inter_of_isOpen_left (dense_nonnegMulLocus hu hv) hUo)
    w.continuous (denseMul hu hv).continuous fun t ⟨htU, htL⟩ ↦ ?_
  rw [← hUw t htU, denseMul_apply_of_mem hu hv htL]

/-- Characterization of `denseMul` (`main.tex`, lines 674–676): `denseMul hu hv = w` if and only
if `u t * v t = w t` on some open dense subset `U ⊆ K`. -/
theorem denseMul_eq_iff {u v w : C(K, EReal)} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    denseMul hu hv = w ↔ ∃ U : Set K, IsOpen U ∧ Dense U ∧ ∀ t ∈ U, u t * v t = w t :=
  ⟨by rintro rfl; exact ⟨nonnegMulLocus u v, isOpen_nonnegMulLocus u v,
        dense_nonnegMulLocus hu hv, fun _ ht ↦ (denseMul_apply_of_mem hu hv ht).symm⟩,
   fun hw ↦ ((existsUnique_mul_of_dense hu hv).unique hw
     ⟨nonnegMulLocus u v, isOpen_nonnegMulLocus u v, dense_nonnegMulLocus hu hv,
       fun _ ht ↦ (denseMul_apply_of_mem hu hv ht).symm⟩).symm⟩

end DenseMul

/-! ### 3. Multiplication on $(X^s)_+$ (`FuncSupCompletion.nonnegMul` and `NonnegCone`) -/

namespace FuncSupCompletion

section PositiveConeProduct

variable {K X : Type*}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [ExtremallyDisconnected K]
  [AddCommGroup X] [Lattice X] [Module ℝ X] {ρ : OrderDenseRieszRep K X}

private lemma eq_of_eqOn_dense_prod {u v : FuncSupCompletion ρ} {U : Set K} (hU : Dense U)
    (huv : ∀ t ∈ U, u t = v t) : u = v :=
  FuncSupCompletion.ext <| DFunLike.coe_injective <|
    Continuous.ext_on hU u.toContinuousMap.continuous v.toContinuousMap.continuous huv

private lemma le_of_leOn_dense_prod {u v : FuncSupCompletion ρ} {U : Set K} (hU : Dense U)
    (huv : ∀ t ∈ U, u t ≤ v t) : u ≤ v := fun t ↦
  closure_minimal (fun s hs ↦ huv s hs)
    (isClosed_le u.toContinuousMap.continuous v.toContinuousMap.continuous) (hU t)

/-- Product of two nonnegative elements `u, v : FuncSupCompletion ρ` (`0 ≤ u`, `0 ≤ v`),
defined via `denseMul` with `0 * ⊤ = 0` (`main.tex`, lines 672–676). -/
noncomputable def nonnegMul {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    FuncSupCompletion ρ :=
  FuncSupCompletion.ofNonneg
    (denseMul_nonneg (u := u.toContinuousMap) (v := v.toContinuousMap) hu hv)

private lemma nonnegMul_congr {u₁ u₂ v₁ v₂ : FuncSupCompletion ρ}
    (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 0 ≤ u₂) (hv₂ : 0 ≤ v₂)
    (hu : u₁ = u₂) (hv : v₁ = v₂) :
    nonnegMul hu₁ hv₁ = nonnegMul hu₂ hv₂ := by
  subst hu; subst hv; rfl

/-- `nonnegMul hu hv` belongs to the positive cone `(X^s)_+`. -/
@[simp]
theorem nonnegMul_nonneg {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ nonnegMul hu hv :=
  denseMul_nonneg (u := u.toContinuousMap) (v := v.toContinuousMap) hu hv

/-- Underlying continuous map of `nonnegMul hu hv`. -/
@[simp]
lemma toContinuousMap_nonnegMul {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (nonnegMul hu hv).toContinuousMap =
      denseMul (u := u.toContinuousMap) (v := v.toContinuousMap) hu hv := rfl

/-- On `nonnegMulLocus u.toContinuousMap v.toContinuousMap`, `nonnegMul hu hv` evaluates to
`u t * v t`. -/
@[simp]
lemma nonnegMul_apply_of_mem {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) {t : K}
    (ht : t ∈ nonnegMulLocus u.toContinuousMap v.toContinuousMap) :
    nonnegMul hu hv t = u t * v t :=
  denseMul_apply_of_mem (u := u.toContinuousMap) (v := v.toContinuousMap) hu hv ht

/-- Whenever both `u t < ⊤` and `v t < ⊤`, `nonnegMul hu hv t = u t * v t`. -/
lemma nonnegMul_apply_of_lt_top {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) {t : K}
    (hut : u t < ⊤) (hvt : v t < ⊤) :
    nonnegMul hu hv t = u t * v t :=
  nonnegMul_apply_of_mem hu hv (Or.inl (Or.inl (Or.inl ⟨hut, hvt⟩)))

/-- Whenever both `0 < u t` and `0 < v t`, `nonnegMul hu hv t = u t * v t`. -/
lemma nonnegMul_apply_of_pos {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) {t : K}
    (hut : 0 < u t) (hvt : 0 < v t) :
    nonnegMul hu hv t = u t * v t :=
  nonnegMul_apply_of_mem hu hv (Or.inl (Or.inl (Or.inr ⟨hut, hvt⟩)))

/-- Characterization of the product on `(X^s)_+` (`main.tex`, lines 674–676): `nonnegMul hu hv = w`
if and only if `u t * v t = w t` on an open dense subset `U ⊆ K` (with `0 * ∞ = 0`). -/
theorem nonnegMul_eq_iff {u v w : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    nonnegMul hu hv = w ↔ ∃ U : Set K, IsOpen U ∧ Dense U ∧ ∀ t ∈ U, u t * v t = w t := by
  rw [← FuncSupCompletion.toContinuousMap_injective.eq_iff, toContinuousMap_nonnegMul]
  exact denseMul_eq_iff (u := u.toContinuousMap) (v := v.toContinuousMap) hu hv

/-- Existence and uniqueness of `w : FuncSupCompletion ρ` satisfying `u t * v t = w t` on an
open dense subset of `K` for `0 ≤ u, 0 ≤ v`. -/
theorem existsUnique_nonnegMul {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃! w : FuncSupCompletion ρ, ∃ U : Set K, IsOpen U ∧ Dense U ∧ ∀ t ∈ U, u t * v t = w t := by
  refine ⟨nonnegMul hu hv, (nonnegMul_eq_iff hu hv).mp rfl, fun w hw ↦ ?_⟩
  exact ((nonnegMul_eq_iff hu hv).mpr hw).symm

/-- Left multiplication by `0` in `(X^s)_+` yields `0`. -/
@[simp]
theorem zero_nonnegMul {v : FuncSupCompletion ρ} (hv : 0 ≤ v) :
    nonnegMul (le_refl (0 : FuncSupCompletion ρ)) hv = 0 :=
  (nonnegMul_eq_iff le_rfl hv).mpr ⟨univ, isOpen_univ, dense_univ, fun _ _ ↦ by simp⟩

/-- Right multiplication by `0` in `(X^s)_+` yields `0`. -/
@[simp]
theorem nonnegMul_zero {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    nonnegMul hu (le_refl (0 : FuncSupCompletion ρ)) = 0 :=
  (nonnegMul_eq_iff hu le_rfl).mpr ⟨univ, isOpen_univ, dense_univ, fun _ _ ↦ by simp⟩

/-- Left multiplication by `ofCInftyNonneg CInfty.zero_le_one` (`1 : CInfty K`) is the identity on
`(X^s)_+`. -/
@[simp]
theorem one_cInfty_nonnegMul {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    nonnegMul (ofCInftyNonneg_nonneg (CInfty.zero_le_one : (0 : CInfty K) ≤ 1)) hu = u :=
  (nonnegMul_eq_iff _ hu).mpr ⟨univ, isOpen_univ, dense_univ, fun _ _ ↦ by simp⟩

/-- Right multiplication by `ofCInftyNonneg CInfty.zero_le_one` (`1 : CInfty K`) is the identity
on `(X^s)_+`. -/
@[simp]
theorem nonnegMul_one_cInfty {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    nonnegMul hu (ofCInftyNonneg_nonneg (CInfty.zero_le_one : (0 : CInfty K) ≤ 1)) = u :=
  (nonnegMul_eq_iff hu _).mpr ⟨univ, isOpen_univ, dense_univ, fun _ _ ↦ by simp⟩

/-- When `ρ e = 1`, `ofX ρ e` is nonnegative in `FuncSupCompletion ρ`. -/
lemma ofX_unit_nonneg {e : X} (hunit : ρ e = 1) : (0 : FuncSupCompletion ρ) ≤ ofX ρ e := by
  intro t
  change (0 : EReal) ≤ (ρ e) t
  rw [hunit, CInfty.one_apply]
  exact zero_le_one

/-- When `ρ e = 1`, `ofX ρ e` acts as left multiplicative identity on `(X^s)_+`. -/
@[simp]
theorem ofX_unit_nonnegMul {e : X} (hunit : ρ e = 1) {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    nonnegMul (ofX_unit_nonneg hunit) hu = u :=
  (nonnegMul_eq_iff _ hu).mpr ⟨univ, isOpen_univ, dense_univ, fun t _ ↦ by
    rw [ofX_apply, hunit, CInfty.one_apply, one_mul]⟩

/-- When `ρ e = 1`, `ofX ρ e` acts as right multiplicative identity on `(X^s)_+`. -/
@[simp]
theorem nonnegMul_ofX_unit {e : X} (hunit : ρ e = 1) {u : FuncSupCompletion ρ} (hu : 0 ≤ u) :
    nonnegMul hu (ofX_unit_nonneg hunit) = u :=
  (nonnegMul_eq_iff hu _).mpr ⟨univ, isOpen_univ, dense_univ, fun t _ ↦ by
    rw [ofX_apply, hunit, CInfty.one_apply, mul_one]⟩

/-- Compatibility of `nonnegMul` with multiplication in the positive cone of $C^\infty(K)$
(`main.tex`, lines 669–676). -/
theorem ofCInftyNonneg_mul {f g : CInfty K} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (ofCInftyNonneg (VectorLattice.IsFAlgebra.mul_nonneg hf hg) : FuncSupCompletion ρ) =
      nonnegMul (ofCInftyNonneg_nonneg hf) (ofCInftyNonneg_nonneg hg) := by
  symm
  refine (nonnegMul_eq_iff (ofCInftyNonneg_nonneg hf) (ofCInftyNonneg_nonneg hg)).mpr ?_
  refine ⟨f.finiteLocus ∩ g.finiteLocus,
    f.isOpen_finiteLocus.inter g.isOpen_finiteLocus,
    f.dense_finiteLocus.inter_of_isOpen_left g.dense_finiteLocus f.isOpen_finiteLocus,
    fun t ht ↦ ?_⟩
  rw [ofCInftyNonneg_apply, ofCInftyNonneg_apply, ofCInftyNonneg_apply, CInfty.mul_apply_of_mem ht]

/-- Commutativity of multiplication on `(X^s)_+`. -/
theorem nonnegMul_comm {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    nonnegMul hu hv = nonnegMul hv hu := by
  refine (nonnegMul_eq_iff hu hv).mpr ⟨nonnegMulLocus v.toContinuousMap u.toContinuousMap,
    isOpen_nonnegMulLocus _ _, dense_nonnegMulLocus hv hu, fun t ht ↦ ?_⟩
  rw [nonnegMul_apply_of_mem hv hu ht, mul_comm]

/-- Monotonicity of multiplication in both factors on `(X^s)_+`. -/
theorem nonnegMul_mono {u₁ u₂ v₁ v₂ : FuncSupCompletion ρ} (hu₁ : 0 ≤ u₁) (hv₁ : 0 ≤ v₁)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    nonnegMul hu₁ hv₁ ≤ nonnegMul (le_trans hu₁ hu) (le_trans hv₁ hv) := by
  have hu₂ : 0 ≤ u₂ := le_trans hu₁ hu
  have hv₂ : 0 ≤ v₂ := le_trans hv₁ hv
  have hD : Dense (nonnegMulLocus u₁.toContinuousMap v₁.toContinuousMap ∩
      nonnegMulLocus u₂.toContinuousMap v₂.toContinuousMap) :=
    (dense_nonnegMulLocus hu₁ hv₁).inter_of_isOpen_left
      (dense_nonnegMulLocus hu₂ hv₂) (isOpen_nonnegMulLocus _ _)
  refine le_of_leOn_dense_prod hD fun t ⟨ht₁, ht₂⟩ ↦ ?_
  change nonnegMul hu₁ hv₁ t ≤ nonnegMul hu₂ hv₂ t
  rw [nonnegMul_apply_of_mem hu₁ hv₁ ht₁, nonnegMul_apply_of_mem hu₂ hv₂ ht₂]
  exact ereal_nonneg_mul_le_mul (hu₁ t) (hv₁ t) (hu t) (hv t)

private lemma dense_triple_nonnegMul {u v w : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    Dense (({t : K | 0 < u t} ∩ {t : K | 0 < v t} ∩ {t : K | 0 < w t}) ∪
      interior {t : K | u t = 0} ∪ interior {t : K | v t = 0} ∪ interior {t : K | w t = 0}) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨t₀, ht₀W⟩
  by_cases hWu : W ⊆ {t : K | u t = 0}
  · exact ⟨t₀, ht₀W, Or.inl (Or.inl (Or.inr (interior_maximal hWu hW ht₀W)))⟩
  obtain ⟨t₁, ht₁W, ht₁u⟩ := Set.not_subset.mp hWu
  have ht₁u_pos : 0 < u t₁ := lt_of_le_of_ne (hu t₁) (Ne.symm ht₁u)
  let W₁ : Set K := W ∩ {t : K | 0 < u t}
  have hW₁ : IsOpen W₁ := hW.inter (isOpen_Ioi.preimage u.toContinuousMap.continuous)
  have ht₁W₁ : t₁ ∈ W₁ := ⟨ht₁W, ht₁u_pos⟩
  by_cases hWv : W₁ ⊆ {t : K | v t = 0}
  · exact ⟨t₁, ht₁W, Or.inl (Or.inr (interior_maximal hWv hW₁ ht₁W₁))⟩
  obtain ⟨t₂, ⟨ht₂W, ht₂u⟩, ht₂v⟩ := Set.not_subset.mp hWv
  have ht₂v_pos : 0 < v t₂ := lt_of_le_of_ne (hv t₂) (Ne.symm ht₂v)
  let W₂ : Set K := W₁ ∩ {t : K | 0 < v t}
  have hW₂ : IsOpen W₂ := hW₁.inter (isOpen_Ioi.preimage v.toContinuousMap.continuous)
  have ht₂W₂ : t₂ ∈ W₂ := ⟨⟨ht₂W, ht₂u⟩, ht₂v_pos⟩
  by_cases hWw : W₂ ⊆ {t : K | w t = 0}
  · exact ⟨t₂, ht₂W, Or.inr (interior_maximal hWw hW₂ ht₂W₂)⟩
  obtain ⟨t₃, ⟨⟨ht₃W, ht₃u⟩, ht₃v⟩, ht₃w⟩ := Set.not_subset.mp hWw
  have ht₃w_pos : 0 < w t₃ := lt_of_le_of_ne (hw t₃) (Ne.symm ht₃w)
  exact ⟨t₃, ht₃W, Or.inl (Or.inl (Or.inl ⟨⟨ht₃u, ht₃v⟩, ht₃w_pos⟩))⟩

/-- Associativity of multiplication on `(X^s)_+`. -/
theorem nonnegMul_assoc {u v w : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    nonnegMul (nonnegMul_nonneg hu hv) hw = nonnegMul hu (nonnegMul_nonneg hv hw) := by
  refine eq_of_eqOn_dense_prod (dense_triple_nonnegMul hu hv hw) fun t ht ↦ ?_
  rcases ht with ((⟨⟨hut, hvt⟩, hwt⟩ | hu_int) | hv_int) | hw_int
  · have huv_val : nonnegMul hu hv t = u t * v t := nonnegMul_apply_of_pos hu hv hut hvt
    have hvw_val : nonnegMul hv hw t = v t * w t := nonnegMul_apply_of_pos hv hw hvt hwt
    have huv_pos : 0 < nonnegMul hu hv t := huv_val ▸ ereal_nonneg_mul_pos hut hvt
    have hvw_pos : 0 < nonnegMul hv hw t := hvw_val ▸ ereal_nonneg_mul_pos hvt hwt
    calc nonnegMul (nonnegMul_nonneg hu hv) hw t
        = nonnegMul hu hv t * w t :=
          nonnegMul_apply_of_pos (nonnegMul_nonneg hu hv) hw huv_pos hwt
      _ = (u t * v t) * w t := by rw [huv_val]
      _ = u t * (v t * w t) := ereal_nonneg_mul_assoc (hu t) (hv t) (hw t)
      _ = u t * nonnegMul hv hw t := by rw [← hvw_val]
      _ = nonnegMul hu (nonnegMul_nonneg hv hw) t :=
          (nonnegMul_apply_of_pos hu (nonnegMul_nonneg hv hw) hut hvw_pos).symm
  · have hsub : interior {s : K | u s = 0} ⊆ {s : K | nonnegMul hu hv s = 0} := fun s hs ↦ by
      have hs0 : u s = 0 := interior_subset hs
      change nonnegMul hu hv s = 0
      rw [nonnegMul_apply_of_mem hu hv (Or.inl (Or.inr hs)), hs0, zero_mul]
    have huv_int : t ∈ interior {s : K | (nonnegMul hu hv).toContinuousMap s = 0} :=
      interior_maximal hsub isOpen_interior hu_int
    have hu_t0 : u t = 0 := interior_subset hu_int
    have huv_t0 : nonnegMul hu hv t = 0 := interior_subset huv_int
    rw [nonnegMul_apply_of_mem (nonnegMul_nonneg hu hv) hw (Or.inl (Or.inr huv_int)),
      nonnegMul_apply_of_mem hu (nonnegMul_nonneg hv hw) (Or.inl (Or.inr hu_int)),
      huv_t0, hu_t0, zero_mul, zero_mul]
  · have hsub1 : interior {s : K | v s = 0} ⊆ {s : K | nonnegMul hu hv s = 0} := fun s hs ↦ by
      have hs0 : v s = 0 := interior_subset hs
      change nonnegMul hu hv s = 0
      rw [nonnegMul_apply_of_mem hu hv (Or.inr hs), hs0, mul_zero]
    have hsub2 : interior {s : K | v s = 0} ⊆ {s : K | nonnegMul hv hw s = 0} := fun s hs ↦ by
      have hs0 : v s = 0 := interior_subset hs
      change nonnegMul hv hw s = 0
      rw [nonnegMul_apply_of_mem hv hw (Or.inl (Or.inr hs)), hs0, zero_mul]
    have huv_int : t ∈ interior {s : K | (nonnegMul hu hv).toContinuousMap s = 0} :=
      interior_maximal hsub1 isOpen_interior hv_int
    have hvw_int : t ∈ interior {s : K | (nonnegMul hv hw).toContinuousMap s = 0} :=
      interior_maximal hsub2 isOpen_interior hv_int
    have huv_t0 : nonnegMul hu hv t = 0 := interior_subset huv_int
    have hvw_t0 : nonnegMul hv hw t = 0 := interior_subset hvw_int
    rw [nonnegMul_apply_of_mem (nonnegMul_nonneg hu hv) hw (Or.inl (Or.inr huv_int)),
      nonnegMul_apply_of_mem hu (nonnegMul_nonneg hv hw) (Or.inr hvw_int),
      huv_t0, hvw_t0, zero_mul, mul_zero]
  · have hsub : interior {s : K | w s = 0} ⊆ {s : K | nonnegMul hv hw s = 0} := fun s hs ↦ by
      have hs0 : w s = 0 := interior_subset hs
      change nonnegMul hv hw s = 0
      rw [nonnegMul_apply_of_mem hv hw (Or.inr hs), hs0, mul_zero]
    have hvw_int : t ∈ interior {s : K | (nonnegMul hv hw).toContinuousMap s = 0} :=
      interior_maximal hsub isOpen_interior hw_int
    have hw_t0 : w t = 0 := interior_subset hw_int
    have hvw_t0 : nonnegMul hv hw t = 0 := interior_subset hvw_int
    rw [nonnegMul_apply_of_mem (nonnegMul_nonneg hu hv) hw (Or.inr hw_int),
      nonnegMul_apply_of_mem hu (nonnegMul_nonneg hv hw) (Or.inr hvw_int),
      hw_t0, hvw_t0, mul_zero, mul_zero]

/-- Left distributivity of multiplication over addition on `(X^s)_+`. -/
theorem nonnegMul_left_distrib {u v w : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    nonnegMul hu (add_nonneg hv hw) = nonnegMul hu hv + nonnegMul hu hw := by
  have hD : Dense (nonnegMulLocus u.toContinuousMap (v + w).toContinuousMap ∩
      (nonnegMulLocus u.toContinuousMap v.toContinuousMap ∩
        nonnegMulLocus u.toContinuousMap w.toContinuousMap)) :=
    (dense_nonnegMulLocus hu (add_nonneg hv hw)).inter_of_isOpen_left
      ((dense_nonnegMulLocus hu hv).inter_of_isOpen_left
        (dense_nonnegMulLocus hu hw) (isOpen_nonnegMulLocus _ _))
      (isOpen_nonnegMulLocus _ _)
  refine eq_of_eqOn_dense_prod hD fun t ⟨ht_vw, ht_v, ht_w⟩ ↦ ?_
  have hvb : ⊥ < v t := (EReal.bot_lt_coe 0).trans_le (hv t)
  have hwb : ⊥ < w t := (EReal.bot_lt_coe 0).trans_le (hw t)
  have huv_b : ⊥ < nonnegMul hu hv t := (EReal.bot_lt_coe 0).trans_le (nonnegMul_nonneg hu hv t)
  have huw_b : ⊥ < nonnegMul hu hw t := (EReal.bot_lt_coe 0).trans_le (nonnegMul_nonneg hu hw t)
  calc nonnegMul hu (add_nonneg hv hw) t
      = u t * (v + w) t := nonnegMul_apply_of_mem hu (add_nonneg hv hw) ht_vw
    _ = u t * (v t + w t) := by rw [add_apply_of_gt_bot hvb hwb]
    _ = u t * v t + u t * w t := ereal_nonneg_left_distrib (hu t) (hv t) (hw t)
    _ = nonnegMul hu hv t + nonnegMul hu hw t := by
        rw [← nonnegMul_apply_of_mem hu hv ht_v, ← nonnegMul_apply_of_mem hu hw ht_w]
    _ = (nonnegMul hu hv + nonnegMul hu hw) t := (add_apply_of_gt_bot huv_b huw_b).symm

/-- Right distributivity of multiplication over addition on `(X^s)_+`. -/
theorem nonnegMul_right_distrib {u v w : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) :
    nonnegMul (add_nonneg hu hv) hw = nonnegMul hu hw + nonnegMul hv hw := by
  rw [nonnegMul_comm (add_nonneg hu hv) hw, nonnegMul_comm hu hw, nonnegMul_comm hv hw]
  exact nonnegMul_left_distrib hw hu hv

/-- Left multiplication in `(X^s)_+` preserves disjointness (`x ⊓ y = 0`). -/
theorem nonnegMul_left_inf_eq_zero {x y z : FuncSupCompletion ρ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxy : x ⊓ y = 0) :
    nonnegMul hz hx ⊓ y = 0 := by
  refine eq_of_eqOn_dense_prod (dense_nonnegMulLocus hz hx) fun t ht ↦ ?_
  change min (nonnegMul hz hx t) (y t) = 0
  rw [nonnegMul_apply_of_mem hz hx ht]
  have hxy_t : min (x t) (y t) = 0 := by simpa using DFunLike.congr_fun hxy t
  rcases min_eq_iff.mp hxy_t with ⟨hx0, _⟩ | ⟨hy0, _⟩
  · rw [hx0, mul_zero]; exact min_eq_left (hy t)
  · rw [hy0]; exact min_eq_right (EReal.mul_nonneg (hz t) (hx t))

/-- Right multiplication in `(X^s)_+` preserves disjointness (`x ⊓ y = 0`). -/
theorem nonnegMul_right_inf_eq_zero {x y z : FuncSupCompletion ρ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hxy : x ⊓ y = 0) :
    nonnegMul hx hz ⊓ y = 0 := by
  rw [nonnegMul_comm hx hz]
  exact nonnegMul_left_inf_eq_zero hx hy hz hxy

/-- Disjoint elements of `(X^s)_+` multiply to zero. -/
theorem nonnegMul_eq_zero_of_inf_eq_zero {x y : FuncSupCompletion ρ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ⊓ y = 0) :
    nonnegMul hx hy = 0 := by
  have h1 : nonnegMul hx hy ⊓ y = 0 := nonnegMul_right_inf_eq_zero hx hy hy hxy
  have h2 : nonnegMul hx hy ⊓ nonnegMul hx hy = 0 :=
    nonnegMul_left_inf_eq_zero hy (nonnegMul_nonneg hx hy) hx (by rwa [inf_comm])
  rwa [inf_idem] at h2

/-! #### Bundled Positive Cone `NonnegCone ρ` (`(X^s)_+`) as an Ordered `CommSemiring` -/

/-- The positive cone `(X^s)_+ = {u ∈ FuncSupCompletion ρ | 0 ≤ u}` equipped with its
commutative semiring and lattice structures (`main.tex`, lines 672–676). -/
@[ext]
structure NonnegCone (ρ : OrderDenseRieszRep K X) where
  /-- The underlying element of `FuncSupCompletion ρ`. -/
  val : FuncSupCompletion ρ
  /-- Proof that `val` is nonnegative. -/
  nonneg : 0 ≤ val

namespace NonnegCone

/-- Coercion from `NonnegCone ρ` to `FuncSupCompletion ρ`. -/
instance instCoeOut : CoeOut (NonnegCone ρ) (FuncSupCompletion ρ) where
  coe := NonnegCone.val

/-- Pointwise evaluation `FunLike` instance on `NonnegCone ρ`. -/
instance instFunLike : FunLike (NonnegCone ρ) K EReal where
  coe u := u.val
  coe_injective _ _ h := NonnegCone.ext (DFunLike.coe_injective h)

@[simp]
lemma val_mk (u : FuncSupCompletion ρ) (hu : 0 ≤ u) :
    ((⟨u, hu⟩ : NonnegCone ρ) : FuncSupCompletion ρ) = u := rfl

lemma val_injective : Function.Injective (NonnegCone.val : NonnegCone ρ → FuncSupCompletion ρ) :=
  fun _ _ h ↦ NonnegCone.ext h

@[simp]
lemma val_inj {u v : NonnegCone ρ} :
    (u : FuncSupCompletion ρ) = (v : FuncSupCompletion ρ) ↔ u = v :=
  val_injective.eq_iff

/-- Zero element of `NonnegCone ρ`. -/
noncomputable instance instZero : Zero (NonnegCone ρ) where
  zero := ⟨0, le_rfl⟩

/-- Multiplicative unit `1` of `NonnegCone ρ` (representing `1 : CInfty K`). -/
noncomputable instance instOne : One (NonnegCone ρ) where
  one := ⟨ofCInftyNonneg (CInfty.zero_le_one : (0 : CInfty K) ≤ 1), ofCInftyNonneg_nonneg _⟩

/-- Default inhabited instance on `NonnegCone ρ`. -/
noncomputable instance instInhabited : Inhabited (NonnegCone ρ) := ⟨0⟩

/-- Addition on `NonnegCone ρ`. -/
noncomputable instance instAdd : Add (NonnegCone ρ) where
  add u v := ⟨u.val + v.val, add_nonneg u.nonneg v.nonneg⟩

/-- Multiplication on `NonnegCone ρ` via `nonnegMul`. -/
noncomputable instance instMul : Mul (NonnegCone ρ) where
  mul u v := ⟨nonnegMul u.nonneg v.nonneg, nonnegMul_nonneg u.nonneg v.nonneg⟩

/-- `ℝ≥0`-scalar multiplication on `NonnegCone ρ`. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 (NonnegCone ρ) where
  smul r u := ⟨r • u.val, smul_nonneg r.2 u.nonneg⟩

/-- Pointwise partial order on `NonnegCone ρ`. -/
noncomputable instance instPartialOrder : PartialOrder (NonnegCone ρ) :=
  PartialOrder.lift NonnegCone.val val_injective

/-- Binary supremum on `NonnegCone ρ`. -/
noncomputable instance instMax : Max (NonnegCone ρ) where
  max u v := ⟨u.val ⊔ v.val, le_sup_of_le_left u.nonneg⟩

/-- Binary infimum on `NonnegCone ρ`. -/
noncomputable instance instMin : Min (NonnegCone ρ) where
  min u v := ⟨u.val ⊓ v.val, le_inf u.nonneg v.nonneg⟩

/-- Lattice structure on `NonnegCone ρ`. -/
noncomputable instance instLattice : Lattice (NonnegCone ρ) :=
  val_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Bottom element `0` on `NonnegCone ρ`. -/
noncomputable instance instOrderBot : OrderBot (NonnegCone ρ) where
  bot := 0
  bot_le u := u.nonneg

/-- Top element `⊤` on `NonnegCone ρ`. -/
noncomputable instance instOrderTop : OrderTop (NonnegCone ρ) where
  top := ⟨⊤, le_top⟩
  le_top u := le_top (a := u.val)

@[simp] lemma val_zero : ((0 : NonnegCone ρ) : FuncSupCompletion ρ) = 0 := rfl
@[simp] lemma val_one : ((1 : NonnegCone ρ) : FuncSupCompletion ρ) =
    ofCInftyNonneg (CInfty.zero_le_one : (0 : CInfty K) ≤ 1) := rfl
@[simp] lemma val_add (u v : NonnegCone ρ) : ((u + v : NonnegCone ρ) : FuncSupCompletion ρ) =
    u.val + v.val := rfl
@[simp] lemma val_mul (u v : NonnegCone ρ) : ((u * v : NonnegCone ρ) : FuncSupCompletion ρ) =
    nonnegMul u.nonneg v.nonneg := rfl

/-- When `ρ e = 1`, the multiplicative unit `1 : NonnegCone ρ` coincides with `ofX ρ e`. -/
theorem val_one_eq_ofX {e : X} (hunit : ρ e = 1) :
    ((1 : NonnegCone ρ) : FuncSupCompletion ρ) = ofX ρ e :=
  DFunLike.ext _ _ fun t ↦ by simp [hunit]

/-- Commutative semiring structure on `(X^s)_+ = NonnegCone ρ` (`main.tex`, lines 668–676). -/
noncomputable instance instCommSemiring : CommSemiring (NonnegCone ρ) where
  add_assoc a b c := NonnegCone.ext (add_assoc a.val b.val c.val)
  zero_add a := NonnegCone.ext (zero_add a.val)
  add_zero a := NonnegCone.ext (add_zero a.val)
  nsmul := nsmulRec
  add_comm a b := NonnegCone.ext (add_comm a.val b.val)
  left_distrib a b c := NonnegCone.ext (nonnegMul_left_distrib a.nonneg b.nonneg c.nonneg)
  right_distrib a b c := NonnegCone.ext (nonnegMul_right_distrib a.nonneg b.nonneg c.nonneg)
  zero_mul a := NonnegCone.ext (zero_nonnegMul a.nonneg)
  mul_zero a := NonnegCone.ext (nonnegMul_zero a.nonneg)
  mul_assoc a b c := NonnegCone.ext (nonnegMul_assoc a.nonneg b.nonneg c.nonneg)
  one_mul a := NonnegCone.ext (one_cInfty_nonnegMul a.nonneg)
  mul_one a := NonnegCone.ext (nonnegMul_one_cInfty a.nonneg)
  mul_comm a b := NonnegCone.ext (nonnegMul_comm a.nonneg b.nonneg)
  npow := npowRec

/-- Translation monotonicity of addition on `NonnegCone ρ`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid (NonnegCone ρ) where
  add_le_add_left a b hab c := IsOrderedAddMonoid.add_le_add_left a.val b.val hab c.val

/-- Left monotonicity of multiplication on `NonnegCone ρ`. -/
theorem mul_le_mul_of_nonneg_left {a b c : NonnegCone ρ} (hbc : b ≤ c) : a * b ≤ a * c :=
  nonnegMul_mono a.nonneg b.nonneg le_rfl hbc

/-- Right monotonicity of multiplication on `NonnegCone ρ`. -/
theorem mul_le_mul_of_nonneg_right {a b c : NonnegCone ρ} (hbc : b ≤ c) : b * a ≤ c * a :=
  nonnegMul_mono b.nonneg a.nonneg hbc le_rfl

end NonnegCone

/-! ### 4. Agreement with Azouzi–Nasri's Product (`[Azouzi:22, Sec. 3.2]`) -/

/-- Bounded truncation `u ∧ n 1` in `(CInfty K)₊` for `u : FuncSupCompletion ρ` (`0 ≤ u`) and
`n : ℕ`. -/
noncomputable def truncCInfty {u : FuncSupCompletion ρ} (hu : 0 ≤ u) (n : ℕ) : CInfty K where
  toContinuousMap := u.toContinuousMap ⊓ ((n : ℝ) • (1 : CInfty K)).toContinuousMap
  dense_finiteLocus := by
    refine Dense.mono (fun t _ ↦ ?_) dense_univ
    have h0 : (0 : EReal) ≤ (u.toContinuousMap ⊓ ((n : ℝ) • (1 : CInfty K)).toContinuousMap) t :=
      le_inf (hu t) (by simp)
    have htop : (u.toContinuousMap ⊓ ((n : ℝ) • (1 : CInfty K)).toContinuousMap) t ≤ (n : EReal) :=
      (inf_le_right : (u.toContinuousMap ⊓ ((n : ℝ) • (1 : CInfty K)).toContinuousMap) ≤
        ((n : ℝ) • (1 : CInfty K)).toContinuousMap) t |>.trans_eq (by simp)
    exact ⟨((EReal.bot_lt_coe 0).trans_le h0).ne', (htop.trans_lt (EReal.coe_lt_top n)).ne⟩

@[simp]
lemma truncCInfty_apply {u : FuncSupCompletion ρ} (hu : 0 ≤ u) (n : ℕ) (t : K) :
    truncCInfty hu n t = u t ⊓ (n : EReal) := by
  change u t ⊓ ((n : ℝ) • (1 : CInfty K)) t = u t ⊓ (n : EReal)
  simp

lemma truncCInfty_nonneg {u : FuncSupCompletion ρ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ truncCInfty hu n := fun t ↦ by
  change (0 : CInfty K) t ≤ truncCInfty hu n t
  rw [CInfty.zero_apply, truncCInfty_apply]
  exact le_inf (hu t) (by simp)

lemma ofCInftyNonneg_truncCInfty_le {u : FuncSupCompletion ρ} (hu : 0 ≤ u) (n : ℕ) :
    (ofCInftyNonneg (truncCInfty_nonneg hu n) : FuncSupCompletion ρ) ≤ u := fun t ↦ by
  change (ofCInftyNonneg (truncCInfty_nonneg hu n) : FuncSupCompletion ρ) t ≤ u t
  rw [ofCInftyNonneg_apply, truncCInfty_apply]
  exact inf_le_left

/-- When `ρ e = 1`, `ofCInftyNonneg (truncCInfty_nonneg hu n)` coincides with
`(n • ofX ρ e) ⊓ u`. -/
theorem ofCInftyNonneg_truncCInfty_eq_nsmul_inf {e : X} (hunit : ρ e = 1)
    {u : FuncSupCompletion ρ} (hu : 0 ≤ u) (n : ℕ) :
    (ofCInftyNonneg (truncCInfty_nonneg hu n) : FuncSupCompletion ρ) =
      (n • ofX ρ e) ⊓ u := by
  have hsmul : n • ofX ρ e = ofX ρ (n • e) := by
    induction n with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, ofX_add, ih]
  refine DFunLike.ext _ _ fun t ↦ ?_
  rw [ofCInftyNonneg_apply, truncCInfty_apply, inf_apply, hsmul, ofX_apply,
    ← Nat.cast_smul_eq_nsmul ℝ n e, map_smul, hunit, CInfty.smul_apply, CInfty.one_apply,
    mul_one, inf_comm]
  rfl

/-- Agreement with `[Azouzi:22, Sec. 3.2]` (truncation supremum formula): for `0 ≤ u, 0 ≤ v` in
`FuncSupCompletion ρ`, `nonnegMul hu hv` is the least upper bound of the sequence of products
`(u ∧ n 1)(v ∧ n 1)` in `(CInfty K)₊`. -/
theorem isLUB_nonnegMul_trunc {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB
      (range fun n : ℕ ↦
        (ofCInftyNonneg (VectorLattice.IsFAlgebra.mul_nonneg
          (truncCInfty_nonneg hu n) (truncCInfty_nonneg hv n)) : FuncSupCompletion ρ))
      (nonnegMul hu hv) := by
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [ofCInftyNonneg_mul (truncCInfty_nonneg hu n) (truncCInfty_nonneg hv n)]
    exact nonnegMul_mono (ofCInftyNonneg_nonneg _) (ofCInftyNonneg_nonneg _)
      (ofCInftyNonneg_truncCInfty_le hu n) (ofCInftyNonneg_truncCInfty_le hv n)
  · refine le_of_leOn_dense_prod (dense_nonnegMulLocus hu hv) fun t ht ↦ ?_
    rw [nonnegMul_apply_of_mem hu hv ht]
    have hp_le : ∀ n : ℕ, (truncCInfty hu n * truncCInfty hv n) t ≤ w t := fun n ↦ by
      simpa using hw ⟨n, rfl⟩ t
    have h0w : (0 : EReal) ≤ w t := by
      have h0 : (0 : EReal) ≤ (truncCInfty hu 0 * truncCInfty hv 0) t :=
        VectorLattice.IsFAlgebra.mul_nonneg (truncCInfty_nonneg hu 0) (truncCInfty_nonneg hv 0) t
      exact h0.trans (hp_le 0)
    have hmul_n : ∀ n : ℕ, min (u t) (n : EReal) * min (v t) (n : EReal) ≤ w t := fun n ↦ by
      have hfin_u : t ∈ (truncCInfty hu n).finiteLocus := by
        have h0 : (0 : EReal) ≤ truncCInfty hu n t := truncCInfty_nonneg hu n t
        have htop : truncCInfty hu n t ≤ (n : EReal) := by
          rw [truncCInfty_apply]; exact inf_le_right
        exact ⟨((EReal.bot_lt_coe 0).trans_le h0).ne', (htop.trans_lt (EReal.coe_lt_top n)).ne⟩
      have hfin_v : t ∈ (truncCInfty hv n).finiteLocus := by
        have h0 : (0 : EReal) ≤ truncCInfty hv n t := truncCInfty_nonneg hv n t
        have htop : truncCInfty hv n t ≤ (n : EReal) := by
          rw [truncCInfty_apply]; exact inf_le_right
        exact ⟨((EReal.bot_lt_coe 0).trans_le h0).ne', (htop.trans_lt (EReal.coe_lt_top n)).ne⟩
      have h := hp_le n
      rwa [CInfty.mul_apply_of_mem ⟨hfin_u, hfin_v⟩, truncCInfty_apply, truncCInfty_apply] at h
    rcases eq_or_ne (u t) 0 with hu0 | hu_ne0
    · rw [hu0, zero_mul]; exact h0w
    rcases eq_or_ne (v t) 0 with hv0 | hv_ne0
    · rw [hv0, mul_zero]; exact h0w
    have hut_pos : 0 < u t := lt_of_le_of_ne (hu t) (Ne.symm hu_ne0)
    have hvt_pos : 0 < v t := lt_of_le_of_ne (hv t) (Ne.symm hv_ne0)
    rcases eq_or_ne (u t) ⊤ with hut_top | hut_ntop
    · rw [hut_top, EReal.top_mul_of_pos hvt_pos]
      by_contra! hw_lt
      lift w t to ℝ using ⟨hw_lt.ne, ((EReal.bot_lt_coe 0).trans_le h0w).ne'⟩ with rw_val hrw
      rcases eq_or_ne (v t) ⊤ with hvt_top | hvt_ntop
      · obtain ⟨n, hn⟩ := exists_nat_gt rw_val
        have h := hmul_n (n + 1)
        rw [hut_top, hvt_top, min_eq_right le_top,
          ← EReal.coe_natCast, ← EReal.coe_mul] at h
        have hle := EReal.coe_le_coe_iff.mp h
        have hn1 : rw_val < ((n + 1 : ℕ) : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
        have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
        linarith
      · lift v t to ℝ using ⟨hvt_ntop, ((EReal.bot_lt_coe 0).trans hvt_pos).ne'⟩ with rv hrv
        have hrv_pos : 0 < rv := EReal.coe_pos.mp hvt_pos
        obtain ⟨n, hn⟩ := exists_nat_gt (max rv (rw_val / rv))
        have hrv_le : rv ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
        have hquot_lt : rw_val / rv < (n : ℝ) := (le_max_right _ _).trans_lt hn
        have h := hmul_n n
        have hinf_v : min (rv : EReal) (n : EReal) = (rv : EReal) :=
          min_eq_left ((EReal.coe_le_coe_iff.mpr hrv_le).trans_eq (by norm_cast))
        rw [hut_top, min_eq_right le_top, hinf_v, ← EReal.coe_natCast, ← EReal.coe_mul] at h
        have hle := EReal.coe_le_coe_iff.mp h
        have hmul_gt : rw_val < (n : ℝ) * rv := by
          have := (div_lt_iff₀ hrv_pos).mp hquot_lt
          linarith
        linarith
    rcases eq_or_ne (v t) ⊤ with hvt_top | hvt_ntop
    · rw [hvt_top, EReal.mul_top_of_pos hut_pos]
      by_contra! hw_lt
      lift w t to ℝ using ⟨hw_lt.ne, ((EReal.bot_lt_coe 0).trans_le h0w).ne'⟩ with rw_val hrw
      lift u t to ℝ using ⟨hut_ntop, ((EReal.bot_lt_coe 0).trans hut_pos).ne'⟩ with ru hru
      have hru_pos : 0 < ru := EReal.coe_pos.mp hut_pos
      obtain ⟨n, hn⟩ := exists_nat_gt (max ru (rw_val / ru))
      have hru_le : ru ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
      have hquot_lt : rw_val / ru < (n : ℝ) := (le_max_right _ _).trans_lt hn
      have h := hmul_n n
      have hinf_u : min (ru : EReal) (n : EReal) = (ru : EReal) :=
        min_eq_left ((EReal.coe_le_coe_iff.mpr hru_le).trans_eq (by norm_cast))
      rw [hvt_top, hinf_u, min_eq_right le_top, ← EReal.coe_natCast, ← EReal.coe_mul] at h
      have hle := EReal.coe_le_coe_iff.mp h
      have hmul_gt : rw_val < ru * (n : ℝ) := by
        have := (div_lt_iff₀ hru_pos).mp hquot_lt
        linarith
      linarith
    lift u t to ℝ using ⟨hut_ntop, ((EReal.bot_lt_coe 0).trans hut_pos).ne'⟩ with ru hru
    lift v t to ℝ using ⟨hvt_ntop, ((EReal.bot_lt_coe 0).trans hvt_pos).ne'⟩ with rv hrv
    obtain ⟨n, hn⟩ := exists_nat_ge (max ru rv)
    have hru_le : (ru : EReal) ≤ (n : EReal) :=
      (EReal.coe_le_coe_iff.mpr ((le_max_left _ _).trans hn)).trans_eq (by norm_cast)
    have hrv_le : (rv : EReal) ≤ (n : EReal) :=
      (EReal.coe_le_coe_iff.mpr ((le_max_right _ _).trans hn)).trans_eq (by norm_cast)
    have h := hmul_n n
    rwa [min_eq_left hru_le, min_eq_left hrv_le] at h

/-- Agreement with `[Azouzi:22, Sec. 3.2]` (minorant supremum formula in
$(X^u)_+ \cong C^\infty(K)_+$): for `0 ≤ u, 0 ≤ v` in `FuncSupCompletion ρ`, `nonnegMul hu hv` is
the least upper bound of all products `f * g` with `f, g ∈ (CInfty K)₊` satisfying `f ≤ u` and
`g ≤ v`. -/
theorem isLUB_nonnegMul_cInfty {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB
      {w : FuncSupCompletion ρ |
        ∃ (f g : CInfty K) (hf : 0 ≤ f) (hg : 0 ≤ g),
          (ofCInftyNonneg hf : FuncSupCompletion ρ) ≤ u ∧
            (ofCInftyNonneg hg : FuncSupCompletion ρ) ≤ v ∧
            w = ofCInftyNonneg (VectorLattice.IsFAlgebra.mul_nonneg hf hg)}
      (nonnegMul hu hv) := by
  have htrunc := isLUB_nonnegMul_trunc hu hv
  refine ⟨?_, fun b hb ↦ htrunc.2 ?_⟩
  · rintro _ ⟨f, g, hf, hg, hfu, hgv, rfl⟩
    rw [ofCInftyNonneg_mul hf hg]
    exact nonnegMul_mono (ofCInftyNonneg_nonneg hf) (ofCInftyNonneg_nonneg hg) hfu hgv
  · rintro _ ⟨n, rfl⟩
    exact hb ⟨truncCInfty hu n, truncCInfty hv n, truncCInfty_nonneg hu n, truncCInfty_nonneg hv n,
      ofCInftyNonneg_truncCInfty_le hu n, ofCInftyNonneg_truncCInfty_le hv n, rfl⟩

/-- Agreement with `[Azouzi:22, Sec. 3.2]` (weak-unit truncation formula): when `ρ e = 1`,
`nonnegMul hu hv` is the least upper bound in `FuncSupCompletion ρ` of
`{((n • ofX ρ e) ⊓ u) * ((n • ofX ρ e) ⊓ v) | n : ℕ}`. -/
theorem isLUB_nonnegMul_of_unit_eq_one {e : X} (hunit : ρ e = 1)
    {u v : FuncSupCompletion ρ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IsLUB
      (range fun n : ℕ ↦
        nonnegMul
          (le_inf (nsmul_nonneg (ofX_unit_nonneg hunit) n) hu)
          (le_inf (nsmul_nonneg (ofX_unit_nonneg hunit) n) hv))
      (nonnegMul hu hv) := by
  have heq : (range fun n : ℕ ↦
        nonnegMul
          (le_inf (nsmul_nonneg (ofX_unit_nonneg hunit) n) hu)
          (le_inf (nsmul_nonneg (ofX_unit_nonneg hunit) n) hv)) =
      (range fun n : ℕ ↦
        (ofCInftyNonneg (VectorLattice.IsFAlgebra.mul_nonneg
          (truncCInfty_nonneg hu n) (truncCInfty_nonneg hv n)) : FuncSupCompletion ρ)) := by
    ext w
    simp only [mem_range]
    refine exists_congr fun n ↦ ?_
    rw [ofCInftyNonneg_mul (truncCInfty_nonneg hu n) (truncCInfty_nonneg hv n),
      nonnegMul_congr _ _ _ _
        (ofCInftyNonneg_truncCInfty_eq_nsmul_inf hunit hu n).symm
        (ofCInftyNonneg_truncCInfty_eq_nsmul_inf hunit hv n).symm]
  rw [heq]
  exact isLUB_nonnegMul_trunc hu hv

end PositiveConeProduct

end FuncSupCompletion

/-! ### 5. Concrete Non-Vacuity & Joint Hypothesis Realization on `StoneSpectrum (Set ℕ)` -/

section NonVacuityStoneNat

/-- The Stone–Čech compactification $\beta\mathbb{N} \cong
\mathrm{StoneSpectrum}(\mathcal{P}(\mathbb{N}))$, an infinite extremally disconnected compact
Hausdorff space. -/
abbrev StoneNatSpace : Type := StoneSpectrum (Set ℕ)

/-- The Dedekind complete Archimedean vector lattice $C(\beta\mathbb{N}, \mathbb{R})$. -/
abbrev StoneNatAlgebra : Type := C(StoneNatSpace, ℝ)

private lemma real_coe_sup (a b : ℝ) : ((a ⊔ b : ℝ) : EReal) = (a : EReal) ⊔ (b : EReal) := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (EReal.coe_le_coe_iff.mpr h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (EReal.coe_le_coe_iff.mpr h)]

/-- Embedding of `C(StoneSpectrum (Set ℕ), ℝ)` into `CInfty (StoneSpectrum (Set ℕ))`. -/
noncomputable def stoneNatCoeCInfty (f : StoneNatAlgebra) : CInfty StoneNatSpace where
  toContinuousMap := ⟨fun t ↦ (f t : EReal), continuous_coe_real_ereal.comp f.continuous⟩
  dense_finiteLocus := Dense.mono
    (fun t _ ↦ ⟨EReal.coe_ne_bot (f t), EReal.coe_ne_top (f t)⟩) dense_univ

/-- Linear embedding of `C(StoneSpectrum (Set ℕ), ℝ)` into `CInfty (StoneSpectrum (Set ℕ))`. -/
noncomputable def stoneNatLinearMap : StoneNatAlgebra →ₗ[ℝ] CInfty StoneNatSpace where
  toFun := stoneNatCoeCInfty
  map_add' f g := DFunLike.ext _ _ fun t ↦
    (EReal.coe_add (f t) (g t)).trans
      (CInfty.add_apply_of_mem (f := stoneNatCoeCInfty f) (g := stoneNatCoeCInfty g)
        ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
         ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩).symm
  map_smul' r f := DFunLike.ext _ _ fun t ↦ EReal.coe_mul r (f t)

/-- Canonical order-dense Riesz representation of `C(StoneSpectrum (Set ℕ), ℝ)` into
`CInfty (StoneSpectrum (Set ℕ))` sending `1` to `1`. -/
noncomputable def stoneNatRep : OrderDenseRieszRep StoneNatSpace StoneNatAlgebra where
  toLinearMap := stoneNatLinearMap
  isOrderDense := by
    refine ⟨fun f g h ↦ ContinuousMap.ext fun t ↦ EReal.coe_injective (DFunLike.congr_fun h t),
      fun f g ↦ DFunLike.ext _ _ fun t ↦ real_coe_sup (f t) (g t),
      fun g hg ↦ ?_⟩
    set h : CInfty StoneNatSpace := g ⊓ 1
    have hh0 : 0 ≤ h := le_inf hg.le CInfty.zero_le_one
    have hh1 : h ≤ 1 := inf_le_right
    have hfin : ∀ t : StoneNatSpace, h t ≠ ⊥ ∧ h t ≠ ⊤ := fun t ↦
      ⟨((EReal.bot_lt_coe 0).trans_le (hh0 t)).ne',
        ((hh1 t).trans_lt (EReal.coe_lt_top (1 : ℝ))).ne⟩
    let f : StoneNatAlgebra :=
      { toFun := fun t ↦ (h t).toReal
        continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
          (EReal.tendsto_toReal (hfin t).2 (hfin t).1).comp
            h.toContinuousMap.continuous.continuousAt }
    have hρf : stoneNatLinearMap f = h :=
      DFunLike.ext _ _ fun t ↦ EReal.coe_toReal (hfin t).2 (hfin t).1
    have hh_pos : 0 < h := by
      refine lt_of_le_of_ne hh0 fun h0 ↦ ?_
      have hex : ∃ t₀ : StoneNatSpace, 0 < g t₀ := by by_contra! hall; exact hg.not_ge hall
      obtain ⟨t₀, ht₀⟩ := hex
      have ht₀_pos : (0 : EReal) < h t₀ := lt_min ht₀ (EReal.coe_pos.mpr zero_lt_one)
      exact ht₀_pos.ne' (by simpa using DFunLike.congr_fun h0.symm t₀)
    refine ⟨f, ?_, ?_⟩
    · rwa [hρf]
    · rw [hρf]
      exact inf_le_left

@[simp]
lemma stoneNatRep_apply (f : StoneNatAlgebra) (t : StoneNatSpace) :
    stoneNatRep f t = (f t : EReal) := rfl

/-- `stoneNatRep` maps the constant function `1 : C(StoneSpectrum (Set ℕ), ℝ)` to `1`. -/
theorem stoneNatRep_one : stoneNatRep (1 : StoneNatAlgebra) = 1 :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- The constant function `1` is a weak order unit in `C(StoneSpectrum (Set ℕ), ℝ)`. -/
theorem isWeakUnit_stoneNat_one : IsWeakUnit (1 : StoneNatAlgebra) := by
  let _ : IsOrderedAddMonoid StoneNatAlgebra :=
    { add_le_add_left := fun _ _ h c t ↦ add_le_add_left (h t) (c t) }
  rw [isWeakUnit_iff_inf_eq_zero]
  refine ⟨fun _ ↦ zero_le_one, fun f hf hinf ↦ ContinuousMap.ext fun t ↦ ?_⟩
  have ht : min (f t) 1 = 0 := DFunLike.congr_fun hinf t
  rcases min_eq_iff.mp ht with ⟨hf0, _⟩ | ⟨h10, _⟩
  · exact hf0
  · exact absurd h10 one_ne_zero

private noncomputable def natAtomClopen (n : ℕ) : Clopens StoneNatSpace :=
  StoneSpectrum.basicClopen ({n} : Set ℕ)

private lemma natAtomClopen_nonempty (n : ℕ) : (natAtomClopen n : Set StoneNatSpace).Nonempty := by
  by_contra! hemp
  have hbot : natAtomClopen n = (⊥ : Clopens StoneNatSpace) :=
    SetLike.coe_injective (hemp.trans (Clopens.coe_bot).symm)
  have h1 : StoneSpectrum.basicClopen ({n} : Set ℕ) = StoneSpectrum.basicClopen (⊥ : Set ℕ) :=
    hbot.trans (Clopens.ext (StoneSpectrum.basicSet_bot (B := Set ℕ)).symm)
  have hsing : ({n} : Set ℕ) = ∅ := StoneSpectrum.basicClopen_injective h1
  exact Set.singleton_ne_empty n hsing

private lemma natAtomClopen_disjoint {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (natAtomClopen m : Set StoneNatSpace) (natAtomClopen n : Set StoneNatSpace) := by
  rw [Set.disjoint_left]
  intro U hm hn
  have hinf : ({m} : Set ℕ) ⊓ ({n} : Set ℕ) ∈ U :=
    StoneSpectrum.inf_mem_iff.mpr ⟨hm, hn⟩
  have hemp : ({m} : Set ℕ) ⊓ ({n} : Set ℕ) = ⊥ := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, rfl⟩; exact hmn rfl
  rw [hemp] at hinf
  exact U.bot_notMem hinf

/-- **Non-vacuity (`X ⊊ X^u`)**: on `X = C(StoneSpectrum (Set ℕ), ℝ)`, there exists an element
`u_fin ∈ CInfty (StoneSpectrum (Set ℕ))` (and hence in `(X^s)_+`) that does not lie in `X`. -/
theorem exists_cInfty_not_mem_range_ofX_stoneNat :
    ∃ (u : CInfty StoneNatSpace) (hu : 0 ≤ u),
      ¬ ∃ f : StoneNatAlgebra, FuncSupCompletion.ofX stoneNatRep f =
        FuncSupCompletion.ofCInftyNonneg hu := by
  let seq : ℕ → CInfty StoneNatSpace := fun n ↦ (n : ℝ) • CInfty.clopenIndicator (natAtomClopen n)
  have hseq_nn : ∀ n : ℕ, 0 ≤ seq n := fun n t ↦ by
    change (0 : EReal) ≤ ((n : ℝ) • CInfty.clopenIndicator (natAtomClopen n)) t
    rw [CInfty.smul_apply]
    by_cases ht : t ∈ natAtomClopen n
    · rw [CInfty.clopenIndicator_of_mem _ ht, mul_one]
      exact EReal.coe_nonneg.mpr (Nat.cast_nonneg n)
    · rw [CInfty.clopenIndicator_of_notMem _ ht, mul_zero]
  obtain ⟨u, hu_lub⟩ := CInfty.exists_isLUB_of_pairwise_disjoint (range_nonempty seq)
    (by rintro _ ⟨n, rfl⟩; exact hseq_nn n)
    (by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      have hmn : m ≠ n := fun h ↦ hne (congrArg seq h)
      rw [VectorLattice.disjoint_iff_of_nonneg (hseq_nn m) (hseq_nn n)]
      refine CInfty.ext <| ContinuousMap.ext fun t ↦ ?_
      change min (seq m t) (seq n t) = 0
      by_cases hm : t ∈ natAtomClopen m
      · have hn : t ∉ natAtomClopen n := Set.disjoint_left.mp (natAtomClopen_disjoint hmn) hm
        have hsn : seq n t = 0 := by
          change ((n : ℝ) • CInfty.clopenIndicator (natAtomClopen n)) t = 0
          rw [CInfty.smul_apply, CInfty.clopenIndicator_of_notMem _ hn, mul_zero]
        rw [hsn]; exact min_eq_right (hseq_nn m t)
      · have hsm : seq m t = 0 := by
          change ((m : ℝ) • CInfty.clopenIndicator (natAtomClopen m)) t = 0
          rw [CInfty.smul_apply, CInfty.clopenIndicator_of_notMem _ hm, mul_zero]
        rw [hsm]; exact min_eq_left (hseq_nn n t))
  have hu_nn : 0 ≤ u := (hseq_nn 0).trans (hu_lub.1 ⟨0, rfl⟩)
  refine ⟨u, hu_nn, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image f.continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt M
  obtain ⟨t, ht⟩ := natAtomClopen_nonempty n
  have hf_le : f t ≤ M := hM ⟨t, mem_univ t, rfl⟩
  have hseq_le : (seq n) t ≤ u t := hu_lub.1 ⟨n, rfl⟩ t
  have hu_eq : u t = (f t : EReal) := by
    have := DFunLike.congr_fun hf t
    simpa [FuncSupCompletion.ofX_apply, FuncSupCompletion.ofCInftyNonneg_apply] using this.symm
  have hseq_val : (seq n) t = ((n : ℝ) : EReal) := by
    change ((n : ℝ) • CInfty.clopenIndicator (natAtomClopen n)) t = ((n : ℝ) : EReal)
    rw [CInfty.smul_apply, CInfty.clopenIndicator_of_mem _ ht, mul_one]
  rw [hseq_val, hu_eq, EReal.coe_le_coe_iff] at hseq_le
  linarith

/-- **Non-vacuity (`X^u ⊊ X^s`, Theorem 9 `\label{P-lambda}`, `[Azouzi:22, Thm. 19]`, and
`0 · ∞ = 0`)**: on `X = C(StoneSpectrum (Set ℕ), ℝ)` with weak unit `1`, there exist nonzero
elements `u, v ∈ (X^s)_+` such that:
1. `u` does not belong to `CInfty` (`X^u`),
2. `0 < sInf {principalBandOnX stoneNatRep (excessPosPart stoneNatRep u 1 r) 1 | r > 0}`
   (jointly realizing Theorem 9 and `[Azouzi:22, Thm. 19]`),
3. `u * 1 = u` while `u * v = 0` under `FuncSupCompletion.nonnegMul` (`0 · ∞ = 0`). -/
theorem exists_nonneg_not_mem_cInfty_and_zero_mul_top_stoneNat :
    ∃ (u v : FuncSupCompletion stoneNatRep) (hu : 0 ≤ u) (hv : 0 ≤ v),
      u ≠ 0 ∧ v ≠ 0 ∧
      (¬ ∃ g : CInfty StoneNatSpace, g.toContinuousMap = u.toContinuousMap) ∧
      0 < sInf {x : StoneNatAlgebra |
        ∃ r : ℝ, 0 < r ∧
          x = principalBandOnX stoneNatRep (FuncSupCompletion.excessPosPart stoneNatRep u 1 r) 1} ∧
      FuncSupCompletion.nonnegMul hu (FuncSupCompletion.ofX_unit_nonneg stoneNatRep_one) = u ∧
      FuncSupCompletion.nonnegMul hu hv = 0 := by
  let V : Clopens StoneNatSpace := natAtomClopen 0
  have hV_ne : (V : Set StoneNatSpace).Nonempty := natAtomClopen_nonempty 0
  have hVc_ne : (Vᶜ : Set StoneNatSpace).Nonempty := by
    obtain ⟨t₁, ht₁⟩ := natAtomClopen_nonempty 1
    exact ⟨t₁, Set.disjoint_right.mp (natAtomClopen_disjoint zero_ne_one) ht₁⟩
  let uC : C(StoneNatSpace, EReal) := piecewiseClopen V (ContinuousMap.const StoneNatSpace ⊤) 0
  let vC : C(StoneNatSpace, EReal) := piecewiseClopen Vᶜ (ContinuousMap.const StoneNatSpace ⊤) 0
  have huC : 0 ≤ uC := fun t ↦ by
    change (0 : EReal) ≤ piecewiseClopen V (ContinuousMap.const StoneNatSpace ⊤) 0 t
    by_cases ht : t ∈ V
    · rw [piecewiseClopen_of_mem V _ _ ht]; exact le_top
    · rw [piecewiseClopen_of_notMem V _ _ ht]; rfl
  have hvC : 0 ≤ vC := fun t ↦ by
    change (0 : EReal) ≤ piecewiseClopen Vᶜ (ContinuousMap.const StoneNatSpace ⊤) 0 t
    by_cases ht : t ∈ Vᶜ
    · rw [piecewiseClopen_of_mem Vᶜ _ _ ht]; exact le_top
    · rw [piecewiseClopen_of_notMem Vᶜ _ _ ht]; rfl
  let u : FuncSupCompletion stoneNatRep := FuncSupCompletion.ofNonneg huC
  let v : FuncSupCompletion stoneNatRep := FuncSupCompletion.ofNonneg hvC
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    obtain ⟨t₀, ht₀⟩ := hV_ne
    have h : u t₀ = 0 := DFunLike.congr_fun h0 t₀
    change piecewiseClopen V (ContinuousMap.const StoneNatSpace ⊤) 0 t₀ = 0 at h
    rw [piecewiseClopen_of_mem V _ _ ht₀] at h
    exact EReal.top_ne_zero h
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    obtain ⟨t₁, ht₁⟩ := hVc_ne
    have h : v t₁ = 0 := DFunLike.congr_fun h0 t₁
    change piecewiseClopen Vᶜ (ContinuousMap.const StoneNatSpace ⊤) 0 t₁ = 0 at h
    rw [piecewiseClopen_of_mem Vᶜ _ _ ht₁] at h
    exact EReal.top_ne_zero h
  have hu_not_cInfty : ¬ ∃ g : CInfty StoneNatSpace, g.toContinuousMap = u.toContinuousMap := by
    rintro ⟨g, hg⟩
    obtain ⟨t₀, ht₀⟩ := hV_ne
    obtain ⟨t₁, ht₁V, ht₁fin⟩ := g.dense_finiteLocus.inter_open_nonempty V V.isOpen ⟨t₀, ht₀⟩
    have h1 : g t₁ = u t₁ := DFunLike.congr_fun hg t₁
    have h2 : u t₁ = ⊤ := piecewiseClopen_of_mem V _ _ ht₁V
    exact ht₁fin.2 (h1.trans h2)
  have hcrit := by
    let _ : IsOrderedAddMonoid StoneNatAlgebra :=
      { add_le_add_left := fun _ _ h c t ↦ add_le_add_left (h t) (c t) }
    exact (FuncSupCompletion.not_mem_cInfty_iff_lt_sInf_principalBandOnX
      stoneNatRep isWeakUnit_stoneNat_one u).mp hu_not_cInfty
  have hmul_zero : FuncSupCompletion.nonnegMul (u := u) (v := v) huC hvC = 0 := by
    refine (FuncSupCompletion.nonnegMul_eq_iff (u := u) (v := v) huC hvC).mpr
      ⟨(V : Set StoneNatSpace) ∪ (Vᶜ : Set StoneNatSpace),
        V.isOpen.union Vᶜ.isOpen,
        by
          have huniv : (V : Set StoneNatSpace) ∪ (Vᶜ : Set StoneNatSpace) = univ :=
            Set.union_compl_self _
          rw [huniv]; exact dense_univ,
        fun t _ ↦ ?_⟩
    by_cases ht : t ∈ V
    · have htc : t ∉ Vᶜ := fun h ↦ h ht
      change piecewiseClopen V (ContinuousMap.const StoneNatSpace ⊤) 0 t *
        piecewiseClopen Vᶜ (ContinuousMap.const StoneNatSpace ⊤) 0 t = 0
      rw [piecewiseClopen_of_mem V _ _ ht, piecewiseClopen_of_notMem Vᶜ _ _ htc,
        ContinuousMap.zero_apply, mul_zero]
    · have htc : t ∈ Vᶜ := ht
      change piecewiseClopen V (ContinuousMap.const StoneNatSpace ⊤) 0 t *
        piecewiseClopen Vᶜ (ContinuousMap.const StoneNatSpace ⊤) 0 t = 0
      rw [piecewiseClopen_of_notMem V _ _ ht, piecewiseClopen_of_mem Vᶜ _ _ htc,
        ContinuousMap.zero_apply, zero_mul]
  exact ⟨u, v, huC, hvC, hu_ne, hv_ne, hu_not_cInfty, hcrit,
    FuncSupCompletion.nonnegMul_ofX_unit stoneNatRep_one huC, hmul_zero⟩

end NonVacuityStoneNat

end Papers.arxiv_2306_06248
