module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, Haonan Zhang,
   "Approximation of polynomials from Walsh tail spaces", arXiv:2311.09021,
   https://arxiv.org/abs/2311.09021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.ChebyshevFourierGrowth
public import PaperLib.Analysis.BooleanFunction.FigielProjection
public import Papers.arxiv_2311_09021.Defs

/-!
# Walsh Tail Approximation for Symmetric Polynomials on the Discrete Hypercube

Formalization of the symmetric-polynomial tail-distance upper bound and the asymptotic lower
bound for elementary symmetric Walsh polynomials from Eskenazis–Zhang (`arXiv:2311.09021`,
*Approximation of polynomials from Walsh tail spaces*):

1. **Symmetric polynomials (`symmPolyCube`) and `thm:symmetric` (`eq:sym`)**: linear combinations
   `symmPolyCube n d α := ∑ l = 0^d α l * elemSymmPolyCube n l` of elementary symmetric
   multilinear polynomials, membership in `walshLowSubspace n d`, exact pairing
   `cubeInner (symmPolyCube n d α) h = ∑ l = 0^d α l * fourierLevelProj l h (fun _ ↦ false)`,
   and the $L^1$ tail-distance upper bound
   `tailInfDist n k 1 (symmPolyCube n d α) ≤ ∑ l = 0^d |α l| * |chebyshevTildeCoeff k l|`
   via `tailInfDist_one_eq_sSup_div_norm` and Figiel's Rademacher projection bound.
2. **Parity-filtered sign combinations (`chebAlternatingSymmPoly`) and `cor` (`eq:cor`)**:
   signed combinations $\varphi_{d, m, n}$ across levels $l \le d$ with $d - l$ even, the
   telescoping identity $\varphi_{d, m, n} - \varphi_{d - 2, m, n} = \pm f_d$ for $2 \le d$,
   dual testing against `chebyshevMeanSum m n`, and the sharp asymptotic matching bound
   `|chebyshevTildeCoeff k d| - eps n ≤ tailInfDist n k 1 (elemSymmPolyCube n d) ≤
   |chebyshevTildeCoeff k d|` with `eps n → 0` as `n → ∞`.
3. **Active joint non-vacuity witnesses on `Fin 4 → Bool`**: concrete exact evaluations of
   `tailInfDist` verifying strict bounds in `tailInfDist_symmPolyCube_le` at `(n, k, d) = (4, 3, 2)`
   and exact matching witnesses for `cor_elemSymmPolyCube_asymptotic` at `(4, 3, 2)` and
   `(4, 3, 1)`.

## Main declarations

- `BooleanFunction.WalshTail.symmPolyCube`, `BooleanFunction.WalshTail.symmPolyCube_def`,
  `BooleanFunction.WalshTail.symmPolyCube_apply`,
  `BooleanFunction.WalshTail.symmPolyCube_mem_walshLowSubspace`,
  `BooleanFunction.WalshTail.cubeInner_symmPolyCube`,
  `BooleanFunction.WalshTail.tailInfDist_symmPolyCube_le`,
  `BooleanFunction.WalshTail.tailInfDist_elemSymmPolyCube_le`.
- `BooleanFunction.WalshTail.chebAlternatingSymmPoly`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_def`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_apply`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_eq_symmPolyCube`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_mem_walshLowSubspace`,
  `BooleanFunction.WalshTail.tailInfDist_chebAlternatingSymmPoly_le`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_one`,
  `BooleanFunction.WalshTail.chebAlternatingSymmPoly_sub_pred_two`,
  `BooleanFunction.WalshTail.cor_elemSymmPolyCube_asymptotic`.
- `BooleanFunction.WalshTail.tailInfDist_symmPolyCube_fin_four_witness`,
  `BooleanFunction.WalshTail.cor_elemSymmPolyCube_four_three_two_witness`,
  `BooleanFunction.WalshTail.cor_elemSymmPolyCube_four_three_one_witness`.

## Source correspondence

- `main.tex`:
  - Lines 198–217, 414–428:
    `BooleanFunction.WalshTail.symmPolyCube`,
    `BooleanFunction.WalshTail.tailInfDist_symmPolyCube_le`.
  - Lines 221–227, 432–498:
    `BooleanFunction.WalshTail.chebAlternatingSymmPoly`,
    `BooleanFunction.WalshTail.cor_elemSymmPolyCube_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace BooleanFunction.WalshTail

open Filter
open scoped BigOperators BooleanFunction Topology

local notation "Ω[" ι "]" => (ι → Bool)

/-! ### 1. Symmetric Polynomials and Upper Tail-Distance Bound -/

section SymmetricUpperBound

/-- Symmetric Walsh polynomial $\sum_{l = 0}^d \alpha_l\,f_l$ of degree at most $d$ on
$(\mathrm{Fin}\,n \to \mathrm{Bool})$, where $f_l = \mathrm{elemSymmPolyCube}\,n\,l$ is the
$l$-th elementary symmetric multilinear polynomial. -/
def symmPolyCube (n d : ℕ) (α : ℕ → ℝ) : Ω[Fin n] → ℝ :=
  fun x ↦ ∑ l ∈ Finset.range (d + 1), α l * elemSymmPolyCube n l x

/-- Definitional unfolding of `symmPolyCube`. -/
lemma symmPolyCube_def (n d : ℕ) (α : ℕ → ℝ) :
    symmPolyCube n d α = fun x ↦ ∑ l ∈ Finset.range (d + 1), α l * elemSymmPolyCube n l x := rfl

/-- Pointwise evaluation of `symmPolyCube`. -/
@[simp, grind =]
lemma symmPolyCube_apply (n d : ℕ) (α : ℕ → ℝ) (x : Ω[Fin n]) :
    symmPolyCube n d α x = ∑ l ∈ Finset.range (d + 1), α l * elemSymmPolyCube n l x := rfl

/-- Every symmetric polynomial `symmPolyCube n d α` belongs to `walshLowSubspace n d`. -/
@[simp]
theorem symmPolyCube_mem_walshLowSubspace (n d : ℕ) (α : ℕ → ℝ) :
    symmPolyCube n d α ∈ walshLowSubspace n d := by
  rw [show symmPolyCube n d α = ∑ l ∈ Finset.range (d + 1), α l • elemSymmPolyCube n l by
    ext x; simp [symmPolyCube_apply, Finset.sum_apply]]
  refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
  exact walshLowSubspace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    (elemSymmPolyCube_mem_walshLowSubspace n l)

/-- Exact pairing of a symmetric polynomial with any function $h$ on the Boolean cube:
$\langle \sum_{l = 0}^d \alpha_l f_l, h \rangle = \sum_{l = 0}^d \alpha_l\,h^{=l}(0)$. -/
theorem cubeInner_symmPolyCube (n d : ℕ) (α : ℕ → ℝ) (h : Ω[Fin n] → ℝ) :
    cubeInner (symmPolyCube n d α) h =
      ∑ l ∈ Finset.range (d + 1), α l * fourierLevelProj l h (fun _ ↦ false) := by
  rw [symmPolyCube_def, cubeInner_sum_left]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [cubeInner_smul_left, cubeInner_elemSymmPolyCube_eq_fourierLevelProj]

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₁ _))
        f =
      @norm (Ω[ι] → ℝ) (@SeminormedAddCommGroup.toNorm _ (@Pi.seminormedAddCommGroup _ _ inst₂ _))
        f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂
  rfl

/-- Upper bound for the $L^1$ distance of a symmetric polynomial from the $k$-th Walsh tail space:
for all $n, k, d \in \mathbb{N}$ and $\alpha : \mathbb{N} \to \mathbb{R}$,
$\inf_{g \in \mathscr{P}_{> k}^n} \bigl\|\sum_{l = 0}^d \alpha_l f_l - g\bigr\|_1 \le
\sum_{l = 0}^d |\alpha_l|\,|\tilde{c}(k, l)|$. -/
theorem tailInfDist_symmPolyCube_le (n k d : ℕ) (α : ℕ → ℝ) :
    tailInfDist n k 1 (symmPolyCube n d α) ≤
      ∑ l ∈ Finset.range (d + 1), |α l| * |Polynomial.Chebyshev.chebyshevTildeCoeff k l| := by
  rw [tailInfDist_one_eq_sSup_div_norm]
  have h1_mem : (1 : Ω[Fin n] → ℝ) ∈ walshLowSubspace n k := hasFourierDegreeLE_const k 1
  have h1_ne : (1 : Ω[Fin n] → ℝ) ≠ 0 := fun h ↦ by
    have hv := congrFun h (fun _ ↦ false)
    simp at hv
  refine csSup_le ⟨cubeInner (symmPolyCube n d α) 1 / ‖(1 : Ω[Fin n] → ℝ)‖,
    1, h1_mem, h1_ne, rfl⟩ ?_
  rintro v ⟨h, hh, hh0, rfl⟩
  have hh_deg : HasFourierDegreeLE k h := mem_walshLowSubspace_iff.mp hh
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  rw [div_le_iff₀ hnorm_pos]
  calc cubeInner (symmPolyCube n d α) h
      ≤ |cubeInner (symmPolyCube n d α) h| := le_abs_self _
    _ = |∑ l ∈ Finset.range (d + 1), α l * fourierLevelProj l h (fun _ ↦ false)| := by
        rw [cubeInner_symmPolyCube]
    _ ≤ ∑ l ∈ Finset.range (d + 1), |α l * fourierLevelProj l h (fun _ ↦ false)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range (d + 1),
          |α l| * (|Polynomial.Chebyshev.chebyshevTildeCoeff k l| * ‖h‖) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (α l))
        have hpt : |fourierLevelProj l h (fun _ ↦ false)| ≤ ‖fourierLevelProj l h‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fourierLevelProj l h) (fun _ ↦ false)
        have hfig := hh_deg.norm_fourierLevelProj_le l
        rw [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype (fourierLevelProj l h),
          norm_eq_of_fintype instFintypeBoolCube Pi.instFintype h] at hfig
        exact hpt.trans hfig
    _ = (∑ l ∈ Finset.range (d + 1),
          |α l| * |Polynomial.Chebyshev.chebyshevTildeCoeff k l|) * ‖h‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Upper bound for the $L^1$ distance of a single elementary symmetric polynomial
`elemSymmPolyCube n d` from the $k$-th Walsh tail space:
$\inf_{g \in \mathscr{P}_{> k}^n} \|f_d - g\|_1 \le |\tilde{c}(k, d)|$. -/
theorem tailInfDist_elemSymmPolyCube_le (n k d : ℕ) :
    tailInfDist n k 1 (elemSymmPolyCube n d) ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff k d| := by
  let α : ℕ → ℝ := fun l ↦ if l = d then 1 else 0
  have hsym : symmPolyCube n d α = elemSymmPolyCube n d := by
    ext x
    rw [symmPolyCube_apply, Finset.sum_eq_single d
      (fun l _ hne ↦ by simp [α, hne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)]
    simp [α]
  have hle := tailInfDist_symmPolyCube_le n k d α
  rw [hsym, Finset.sum_eq_single d
    (fun l _ hne ↦ by simp [α, hne])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot)] at hle
  simpa [α] using hle

end SymmetricUpperBound

/-! ### 2. Parity-Filtered Sign Combinations and Asymptotic Lower Bound -/

section ParityFilteredAndAsymptotic

/-- Parity-filtered Chebyshev sign combination of elementary symmetric polynomials up to degree
$d$: $\varphi_{d, m, n}(x) := \sum_{\substack{0 \le l \le d \\ 2 \mid (d - l)}}
\mathrm{sgn}_+(\beta_{l, m, n})\,f_l(x)$, where $\mathrm{sgn}_+(c) = 1$ for $c \ge 0$ and
$-1$ for $c < 0$. -/
def chebAlternatingSymmPoly (d m n : ℕ) : Ω[Fin n] → ℝ :=
  fun x ↦ ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
    (if 0 ≤ chebyshevMeanCoeff l m n then (1 : ℝ) else -1) * elemSymmPolyCube n l x

/-- Definitional unfolding of `chebAlternatingSymmPoly`. -/
lemma chebAlternatingSymmPoly_def (d m n : ℕ) :
    chebAlternatingSymmPoly d m n = fun x ↦
      ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
        (if 0 ≤ chebyshevMeanCoeff l m n then (1 : ℝ) else -1) * elemSymmPolyCube n l x := rfl

/-- Pointwise evaluation of `chebAlternatingSymmPoly`. -/
@[simp, grind =]
lemma chebAlternatingSymmPoly_apply (d m n : ℕ) (x : Ω[Fin n]) :
    chebAlternatingSymmPoly d m n x =
      ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
        (if 0 ≤ chebyshevMeanCoeff l m n then (1 : ℝ) else -1) * elemSymmPolyCube n l x := rfl

/-- Expresses `chebAlternatingSymmPoly d m n` as an instance of `symmPolyCube`. -/
lemma chebAlternatingSymmPoly_eq_symmPolyCube (d m n : ℕ) :
    chebAlternatingSymmPoly d m n =
      symmPolyCube n d (fun l ↦
        if Even (d - l) then (if 0 ≤ chebyshevMeanCoeff l m n then (1 : ℝ) else -1) else 0) := by
  ext x
  rw [chebAlternatingSymmPoly_apply, symmPolyCube_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

/-- Every `chebAlternatingSymmPoly d m n` belongs to `walshLowSubspace n d`. -/
@[simp]
theorem chebAlternatingSymmPoly_mem_walshLowSubspace (d m n : ℕ) :
    chebAlternatingSymmPoly d m n ∈ walshLowSubspace n d := by
  rw [chebAlternatingSymmPoly_eq_symmPolyCube]
  exact symmPolyCube_mem_walshLowSubspace n d _

/-- Upper bound on the $L^1$ tail distance of `chebAlternatingSymmPoly d m n` obtained from
`tailInfDist_symmPolyCube_le`. -/
theorem tailInfDist_chebAlternatingSymmPoly_le (d m k n : ℕ) :
    tailInfDist n k 1 (chebAlternatingSymmPoly d m n) ≤
      ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
        |Polynomial.Chebyshev.chebyshevTildeCoeff k l| := by
  rw [chebAlternatingSymmPoly_eq_symmPolyCube]
  refine (tailInfDist_symmPolyCube_le n k d _).trans_eq ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hev : Even (d - l)
  · split_ifs <;> simp
  · simp [hev]

private lemma filter_even_sub_one :
    (Finset.range 2).filter (fun l ↦ Even (1 - l)) = {1} := by decide

private lemma filter_even_sub_eq_insert {d : ℕ} (hd : 2 ≤ d) :
    (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)) =
      insert d ((Finset.range (d - 2 + 1)).filter (fun l ↦ Even (d - 2 - l))) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hlt, hev⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · have hne : l ≠ d - 1 := by
        rintro rfl
        rw [show d - (d - 1) = 1 by omega] at hev
        exact Nat.not_even_one hev
      right
      refine ⟨by omega, ?_⟩
      rw [show d - l = (d - 2 - l) + 2 by omega] at hev
      exact (Nat.even_add.mp hev).mpr even_two
    · left; rfl
  · rintro (rfl | ⟨hlt, hev⟩)
    · exact ⟨Nat.lt_succ_self _, by simp⟩
    · refine ⟨by omega, ?_⟩
      rw [show d - l = (d - 2 - l) + 2 by omega]
      exact hev.add even_two

private lemma not_mem_filter_even_sub_pred_two {d : ℕ} (hd : 2 ≤ d) :
    d ∉ (Finset.range (d - 2 + 1)).filter (fun l ↦ Even (d - 2 - l)) := by
  simp only [Finset.mem_filter, Finset.mem_range, not_and]
  intro hlt
  omega

/-- Degree-$1$ identity for `chebAlternatingSymmPoly`: only the $l = 1$ term survives. -/
lemma chebAlternatingSymmPoly_one (m n : ℕ) (x : Ω[Fin n]) :
    chebAlternatingSymmPoly 1 m n x =
      (if 0 ≤ chebyshevMeanCoeff 1 m n then (1 : ℝ) else -1) * elemSymmPolyCube n 1 x := by
  rw [chebAlternatingSymmPoly_apply, filter_even_sub_one, Finset.sum_singleton]

/-- Telescoping difference identity for $2 \le d$:
$\varphi_{d, m, n} - \varphi_{d - 2, m, n} = \pm f_d$. -/
lemma chebAlternatingSymmPoly_sub_pred_two {d : ℕ} (hd : 2 ≤ d) (m n : ℕ) (x : Ω[Fin n]) :
    chebAlternatingSymmPoly d m n x - chebAlternatingSymmPoly (d - 2) m n x =
      (if 0 ≤ chebyshevMeanCoeff d m n then (1 : ℝ) else -1) * elemSymmPolyCube n d x := by
  rw [chebAlternatingSymmPoly_apply, chebAlternatingSymmPoly_apply,
    filter_even_sub_eq_insert hd, Finset.sum_insert (not_mem_filter_even_sub_pred_two hd)]
  ring

private lemma chebyshevTildeCoeff_eq_coeff_T_even_sub {k d l : ℕ} (hdk : d ≤ k)
    (hld : l ≤ d) (heven_dl : Even (d - l)) :
    let m := if Even (k - d) then k else k - 1
    Polynomial.Chebyshev.chebyshevTildeCoeff k l = (Polynomial.Chebyshev.T ℝ m).coeff l := by
  intro m
  by_cases hkd : Even (k - d)
  · have hm : m = k := by simp [m, hkd]
    have hkl : Even (k - l) := by
      obtain ⟨r, hr⟩ := hkd
      obtain ⟨s, hs⟩ := heven_dl
      exact ⟨r + s, by omega⟩
    rw [hm, Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even (hld.trans hdk) hkl]
  · have hodd_kd : Odd (k - d) := Nat.not_even_iff_odd.mp hkd
    have hk1 : 1 ≤ k := by obtain ⟨r, hr⟩ := hodd_kd; omega
    have hm : m = k - 1 := by simp [m, hkd]
    have hodd_kl : Odd (k - l) := by
      obtain ⟨r, hr⟩ := hodd_kd
      obtain ⟨s, hs⟩ := heven_dl
      exact ⟨r + s, by omega⟩
    rw [hm, Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd hodd_kl,
      show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]

private lemma cubeInner_chebAlternatingSymmPoly_chebyshevMeanSum (d m : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    cubeInner (chebAlternatingSymmPoly d m n) (chebyshevMeanSum m n) =
      ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
        |fourierLevelProj l (chebyshevMeanSum m n) (fun _ ↦ false)| := by
  rw [chebAlternatingSymmPoly_eq_symmPolyCube, cubeInner_symmPolyCube, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hev : Even (d - l)
  · simp only [hev, ↓reduceIte]
    rw [fourierLevelProj_chebyshevMeanSum_false l m hn]
    have hch : 0 ≤ (n.choose l : ℝ) := Nat.cast_nonneg _
    split_ifs with hc
    · rw [one_mul, abs_of_nonneg (mul_nonneg hch hc)]
    · have hlt : chebyshevMeanCoeff l m n < 0 := lt_of_not_ge hc
      rw [neg_one_mul, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hch hlt.le)]
  · simp [hev]

private lemma sum_abs_coeff_T_sub_le_tailInfDist_chebAlternatingSymmPoly {d m k n : ℕ}
    (hn : 1 ≤ n) (hdm : d ≤ m) (hmk : m ≤ k) :
    (∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
        |(Polynomial.Chebyshev.T ℝ m).coeff l|) -
      ((d + 1 : ℝ) * chebyshevGrowthConst m + 1) / (n : ℝ) ≤
      tailInfDist n k 1 (chebAlternatingSymmPoly d m n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let F : Finset ℕ := (Finset.range (d + 1)).filter (fun l ↦ Even (d - l))
  have hmem : chebyshevMeanSum m n ∈ walshLowSubspace n k :=
    mem_walshLowSubspace_iff.mpr ((hasFourierDegreeLE_chebyshevMeanSum m hn).mono hmk)
  have hne : chebyshevMeanSum m n ≠ 0 := fun h ↦ by
    have hv := congrFun h (fun _ ↦ false)
    rw [chebyshevMeanSum_false m hn, Pi.zero_apply] at hv
    exact one_ne_zero hv
  have hnorm_eq : ‖chebyshevMeanSum m n‖ = 1 :=
    le_antisymm (norm_chebyshevMeanSum_le_one m hn) (by
      simpa only [Real.norm_eq_abs, chebyshevMeanSum_false m hn, abs_one] using
        norm_le_pi_norm (chebyshevMeanSum m n) (fun _ ↦ false))
  have hdual : cubeInner (chebAlternatingSymmPoly d m n) (chebyshevMeanSum m n) ≤
      tailInfDist n k 1 (chebAlternatingSymmPoly d m n) := by
    simpa only [hnorm_eq, div_one] using
      cubeInner_div_norm_le_tailInfDist (f := chebAlternatingSymmPoly d m n) hmem hne
  rw [cubeInner_chebAlternatingSymmPoly_chebyshevMeanSum d m hn] at hdual
  have hterm : ∀ l ∈ F,
      |(Polynomial.Chebyshev.T ℝ m).coeff l| - chebyshevGrowthConst m / (n : ℝ) ≤
        |fourierLevelProj l (chebyshevMeanSum m n) (fun _ ↦ false)| := fun l hl ↦ by
    have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
    have herr := abs_fourierLevelProj_chebyshevMeanSum_sub_coeff_le (k := m) hn (hld.trans hdm)
    have htri := abs_sub_abs_le_abs_sub
      ((Polynomial.Chebyshev.T ℝ m).coeff l) (fourierLevelProj l (chebyshevMeanSum m n)
        (fun _ ↦ false))
    rw [abs_sub_comm] at herr
    linarith [htri, herr]
  have hsum_term :
      (∑ l ∈ F, |(Polynomial.Chebyshev.T ℝ m).coeff l|) -
          (F.card : ℝ) * (chebyshevGrowthConst m / (n : ℝ)) ≤
        ∑ l ∈ F, |fourierLevelProj l (chebyshevMeanSum m n) (fun _ ↦ false)| := by
    calc (∑ l ∈ F, |(Polynomial.Chebyshev.T ℝ m).coeff l|) -
            (F.card : ℝ) * (chebyshevGrowthConst m / (n : ℝ))
        = ∑ l ∈ F,
            (|(Polynomial.Chebyshev.T ℝ m).coeff l| - chebyshevGrowthConst m / (n : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ l ∈ F, |fourierLevelProj l (chebyshevMeanSum m n) (fun _ ↦ false)| :=
          Finset.sum_le_sum hterm
  have hcard_le : (F.card : ℝ) ≤ (d + 1 : ℝ) := by
    have hnat : F.card ≤ d + 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (d + 1))
    exact_mod_cast hnat
  have herr_le : (F.card : ℝ) * (chebyshevGrowthConst m / (n : ℝ)) ≤
      ((d + 1 : ℝ) * chebyshevGrowthConst m + 1) / (n : ℝ) := by
    have hc_nn : 0 ≤ chebyshevGrowthConst m / (n : ℝ) :=
      div_nonneg (chebyshevGrowthConst_nonneg m) hn_pos.le
    calc (F.card : ℝ) * (chebyshevGrowthConst m / (n : ℝ))
        ≤ (d + 1 : ℝ) * (chebyshevGrowthConst m / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le hc_nn
      _ = (d + 1 : ℝ) * chebyshevGrowthConst m / (n : ℝ) := by ring
      _ ≤ ((d + 1 : ℝ) * chebyshevGrowthConst m + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
  linarith [hdual, hsum_term, herr_le]

/-- **Asymptotic sharpness of the tail-distance bound for elementary symmetric polynomials**
(`main.tex:221–227`, , ): for every $1 \le d \le k$, there exists a
sequence $\varepsilon_n > 0$ with $\varepsilon_n \to 0$ as $n \to \infty$ such that for all
$n \ge k$, $|\tilde{c}(k, d)| - \varepsilon_n \le \inf_{g \in \mathscr{P}_{> k}^n} \|f_d - g\|_1
\le |\tilde{c}(k, d)|$. -/
theorem cor_elemSymmPolyCube_asymptotic (k d : ℕ) (hd : 1 ≤ d) (hdk : d ≤ k) :
    ∃ eps : ℕ → ℝ,
      (∀ n : ℕ, k ≤ n → 0 < eps n) ∧
      (∀ n : ℕ, k ≤ n →
        |Polynomial.Chebyshev.chebyshevTildeCoeff k d| - eps n ≤
          tailInfDist n k 1 (elemSymmPolyCube n d) ∧
        tailInfDist n k 1 (elemSymmPolyCube n d) ≤
          |Polynomial.Chebyshev.chebyshevTildeCoeff k d|) ∧
      Tendsto eps atTop (𝓝 0) := by
  let m : ℕ := if Even (k - d) then k else k - 1
  have hdm : d ≤ m := by
    dsimp [m]
    split_ifs with hev
    · exact hdk
    · have hodd : Odd (k - d) := Nat.not_even_iff_odd.mp hev
      obtain ⟨r, hr⟩ := hodd
      omega
  have hmk : m ≤ k := by dsimp [m]; split_ifs <;> omega
  let C : ℝ := (d + 1 : ℝ) * chebyshevGrowthConst m + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ (d + 1 : ℝ) * chebyshevGrowthConst m :=
      mul_nonneg (by positivity) (chebyshevGrowthConst_nonneg m)
    linarith
  let eps : ℕ → ℝ := fun n ↦ C / ((max 1 n : ℕ) : ℝ)
  refine ⟨eps, fun n hkn ↦ ?_, fun n hkn ↦ ⟨?_, tailInfDist_elemSymmPolyCube_le n k d⟩, ?_⟩
  · have hm_pos : (0 : ℝ) < ((max 1 n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max 1 n)
    exact div_pos hC_pos hm_pos
  · have hn1 : 1 ≤ n := by omega
    have heps_eq : eps n = C / (n : ℝ) := by
      dsimp [eps]
      rw [max_eq_right hn1]
    rw [heps_eq]
    have hlow_phi := sum_abs_coeff_T_sub_le_tailInfDist_chebAlternatingSymmPoly
      (d := d) (k := k) hn1 hdm hmk
    rcases eq_or_lt_of_le hd with rfl | hd1
    · have hphi1 : chebAlternatingSymmPoly 1 m n =
          (if 0 ≤ chebyshevMeanCoeff 1 m n then (1 : ℝ) else -1) • elemSymmPolyCube n 1 :=
        funext fun x ↦ chebAlternatingSymmPoly_one m n x
      have hdist_eq : tailInfDist n k 1 (chebAlternatingSymmPoly 1 m n) =
          tailInfDist n k 1 (elemSymmPolyCube n 1) := by
        rw [hphi1, tailInfDist_smul]
        have hs : |(if 0 ≤ chebyshevMeanCoeff 1 m n then (1 : ℝ) else -1)| = 1 := by
          split_ifs <;> norm_num
        rw [hs, one_mul]
      rw [filter_even_sub_one, Finset.sum_singleton] at hlow_phi
      have htilde1 : |Polynomial.Chebyshev.chebyshevTildeCoeff k 1| =
          |(Polynomial.Chebyshev.T ℝ m).coeff 1| :=
        congrArg abs (chebyshevTildeCoeff_eq_coeff_T_even_sub hdk le_rfl (by simp))
      rw [htilde1, ← hdist_eq]
      exact hlow_phi
    · have hd2 : 2 ≤ d := hd1
      let s : ℝ := if 0 ≤ chebyshevMeanCoeff d m n then (1 : ℝ) else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsplit : chebAlternatingSymmPoly d m n =
          s • elemSymmPolyCube n d + chebAlternatingSymmPoly (d - 2) m n := by
        ext x
        have hsub := chebAlternatingSymmPoly_sub_pred_two hd2 m n x
        change chebAlternatingSymmPoly d m n x - chebAlternatingSymmPoly (d - 2) m n x =
          s * elemSymmPolyCube n d x at hsub
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have htri : tailInfDist n k 1 (chebAlternatingSymmPoly d m n) ≤
          tailInfDist n k 1 (elemSymmPolyCube n d) +
            tailInfDist n k 1 (chebAlternatingSymmPoly (d - 2) m n) := by
        calc tailInfDist n k 1 (chebAlternatingSymmPoly d m n)
            ≤ tailInfDist n k 1 (s • elemSymmPolyCube n d) +
                tailInfDist n k 1 (chebAlternatingSymmPoly (d - 2) m n) :=
              hsplit ▸ tailInfDist_add_le le_rfl _ _
          _ = tailInfDist n k 1 (elemSymmPolyCube n d) +
                tailInfDist n k 1 (chebAlternatingSymmPoly (d - 2) m n) := by
              rw [tailInfDist_smul, hs_abs, one_mul]
      have hupp_prev : tailInfDist n k 1 (chebAlternatingSymmPoly (d - 2) m n) ≤
          ∑ l ∈ (Finset.range (d - 2 + 1)).filter (fun l ↦ Even (d - 2 - l)),
            |(Polynomial.Chebyshev.T ℝ m).coeff l| := by
        refine (tailInfDist_chebAlternatingSymmPoly_le (d - 2) m k n).trans_eq ?_
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        obtain ⟨hl_lt, hev_prev⟩ := Finset.mem_filter.mp hl
        have hl_le : l ≤ d - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_lt)
        have hev_dl : Even (d - l) := by
          rw [show d - l = (d - 2 - l) + 2 by omega]
          exact hev_prev.add even_two
        exact congrArg abs (chebyshevTildeCoeff_eq_coeff_T_even_sub hdk (by omega) hev_dl)
      have hsum_split :
          ∑ l ∈ (Finset.range (d + 1)).filter (fun l ↦ Even (d - l)),
              |(Polynomial.Chebyshev.T ℝ m).coeff l| =
            |(Polynomial.Chebyshev.T ℝ m).coeff d| +
              ∑ l ∈ (Finset.range (d - 2 + 1)).filter (fun l ↦ Even (d - 2 - l)),
                |(Polynomial.Chebyshev.T ℝ m).coeff l| := by
        rw [filter_even_sub_eq_insert hd2,
          Finset.sum_insert (not_mem_filter_even_sub_pred_two hd2)]
      have htilded : |Polynomial.Chebyshev.chebyshevTildeCoeff k d| =
          |(Polynomial.Chebyshev.T ℝ m).coeff d| :=
        congrArg abs (chebyshevTildeCoeff_eq_coeff_T_even_sub hdk le_rfl (by simp))
      linarith [hlow_phi, htri, hupp_prev, hsum_split, htilded]
  · refine (tendsto_const_div_atTop_nhds_zero_nat C).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [eps]
    rw [max_eq_right hn]

end ParityFilteredAndAsymptotic

/-! ### 3. Active Joint Non-Vacuity Witnesses on `Fin 4 → Bool` -/

section Witnesses

private def fin4BoolEquiv : Ω[Fin 4] ≃ Bool × Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl

private lemma sum_fin4Bool (φ : Ω[Fin 4] → ℝ) :
    (@Finset.sum Ω[Fin 4] ℝ _ (@Finset.univ Ω[Fin 4] instFintypeBoolCube) φ) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, φ ![a, b, c, d] := by
  have hu : (@Finset.univ Ω[Fin 4] instFintypeBoolCube) = (@Finset.univ Ω[Fin 4] Pi.instFintype) :=
    by ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [hu, Fintype.sum_equiv fin4BoolEquiv φ (fun p ↦ φ ![p.1, p.2.1, p.2.2.1, p.2.2.2])
    (fun x ↦ by dsimp [fin4BoolEquiv]; congr 1; ext i; fin_cases i <;> rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type]

private lemma cubeExpect_eq_sum_fin4 (φ : Ω[Fin 4] → ℝ) :
    cubeExpect φ =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, φ ![a, b, c, d]) / 16 := by
  rw [cubeExpect_def, Fintype.card_fin, sum_fin4Bool]
  norm_num

private lemma cubeELpNorm_one_eq_sum_fin4 (φ : Ω[Fin 4] → ℝ) :
    cubeELpNorm 1 φ =
      (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, |φ ![a, b, c, d]|) / 16 := by
  rw [cubeELpNorm_one_eq, cubeExpect_eq_sum_fin4]

private lemma elemSymmPolyCube_four_two_eq (x : Ω[Fin 4]) :
    elemSymmPolyCube 4 2 x = (rademacherSum 4 x ^ 2 - 4) / 2 := by
  have hrec := mul_elemSymmRaw_add_two 4 0 x
  rw [elemSymmRaw_one, elemSymmRaw_zero] at hrec
  norm_num at hrec
  rw [elemSymmPolyCube_def]
  linarith

private lemma abs_chebyshevTildeCoeff_three_one :
    |Polynomial.Chebyshev.chebyshevTildeCoeff 3 1| = 3 := by
  rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_even (by decide) (by decide),
    show ((3 : ℕ) : ℤ) = 3 by rfl, Polynomial.Chebyshev.coeff_T_three.2.1]
  norm_num

private lemma abs_chebyshevTildeCoeff_three_two :
    |Polynomial.Chebyshev.chebyshevTildeCoeff 3 2| = 2 := by
  rw [Polynomial.Chebyshev.chebyshevTildeCoeff_eq_of_odd (by decide),
    show ((3 : ℕ) : ℤ) - 1 = 2 by rfl, Polynomial.Chebyshev.T_two]
  simp [Polynomial.coeff_one]

/-- Active non-vacuity witness for `tailInfDist_symmPolyCube_le` on `Fin 4 → Bool` with
`d = 2, k = 3` and $f = 2 f_0 - f_1 + f_2$: `0 < tailInfDist 4 3 1 f = 2 < 7`. -/
theorem tailInfDist_symmPolyCube_fin_four_witness :
    let α : ℕ → ℝ := fun l ↦ if l = 0 then 2 else if l = 1 then -1 else if l = 2 then 1 else 0
    symmPolyCube 4 2 α =
      (fun x ↦ 2 * elemSymmPolyCube 4 0 x - elemSymmPolyCube 4 1 x + elemSymmPolyCube 4 2 x) ∧
      0 < tailInfDist 4 3 1 (symmPolyCube 4 2 α) ∧
      tailInfDist 4 3 1 (symmPolyCube 4 2 α) = 2 ∧
      ∑ l ∈ Finset.range 3, |α l| * |Polynomial.Chebyshev.chebyshevTildeCoeff 3 l| = 7 ∧
      tailInfDist 4 3 1 (symmPolyCube 4 2 α) <
        ∑ l ∈ Finset.range 3, |α l| * |Polynomial.Chebyshev.chebyshevTildeCoeff 3 l| := by
  intro α
  have hform : symmPolyCube 4 2 α = fun x ↦
      2 * elemSymmPolyCube 4 0 x - elemSymmPolyCube 4 1 x + elemSymmPolyCube 4 2 x := by
    ext x
    rw [symmPolyCube_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [α]
    norm_num
    ring
  have hf_val : ∀ x : Ω[Fin 4], symmPolyCube 4 2 α x =
      2 - rademacherSum 4 x + (rademacherSum 4 x ^ 2 - 4) / 2 := fun x ↦ by
    rw [congrFun hform x, elemSymmPolyCube_zero, elemSymmPolyCube_one,
      elemSymmPolyCube_four_two_eq, mul_one]
  have hE_f : cubeExpect (symmPolyCube 4 2 α) = 2 := by
    rw [cubeExpect_eq_sum_fin4]
    simp only [hf_val, Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h1_mem : (1 : Ω[Fin 4] → ℝ) ∈ walshLowSubspace 4 3 := hasFourierDegreeLE_const 3 1
  have h1_ne : (1 : Ω[Fin 4] → ℝ) ≠ 0 := fun h ↦ by
    have hv := congrFun h (fun _ ↦ false)
    simp at hv
  have hnorm_one : ‖(1 : Ω[Fin 4] → ℝ)‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
    (by simp)
  have hlow : 2 ≤ tailInfDist 4 3 1 (symmPolyCube 4 2 α) := by
    have hdiv := cubeInner_div_norm_le_tailInfDist (f := symmPolyCube 4 2 α) h1_mem h1_ne
    have hinner : cubeInner (symmPolyCube 4 2 α) 1 = 2 := by
      rw [cubeInner_def]
      simpa only [Pi.one_apply, mul_one] using hE_f
    rwa [hinner, hnorm_one, div_one] at hdiv
  have hupp : tailInfDist 4 3 1 (symmPolyCube 4 2 α) ≤ 2 := by
    refine (tailInfDist_le (r := 1) (f := symmPolyCube 4 2 α)
      (walshTailSubspace 4 3).zero_mem).trans_eq ?_
    rw [sub_zero, cubeELpNorm_one_eq_sum_fin4]
    simp only [hf_val, Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdist : tailInfDist 4 3 1 (symmPolyCube 4 2 α) = 2 := le_antisymm hupp hlow
  have hrhs : ∑ l ∈ Finset.range 3,
      |α l| * |Polynomial.Chebyshev.chebyshevTildeCoeff 3 l| = 7 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Polynomial.Chebyshev.abs_chebyshevTildeCoeff_zero_right,
      abs_chebyshevTildeCoeff_three_one, abs_chebyshevTildeCoeff_three_two]
    simp only [α]
    norm_num
  refine ⟨hform, by linarith, hdist, hrhs, by linarith⟩

/-- Active joint non-vacuity witness for `cor_elemSymmPolyCube_asymptotic` at
`(n, k, d) = (4, 3, 2)`. -/
theorem cor_elemSymmPolyCube_four_three_two_witness :
    |Polynomial.Chebyshev.chebyshevTildeCoeff 3 2| = 2 ∧
      tailInfDist 4 3 1 (elemSymmPolyCube 4 2) = 3 / 2 ∧
      0 < tailInfDist 4 3 1 (elemSymmPolyCube 4 2) ∧
      ∃ eps : ℕ → ℝ,
        0 < eps 4 ∧
        |Polynomial.Chebyshev.chebyshevTildeCoeff 3 2| - eps 4 ≤
          tailInfDist 4 3 1 (elemSymmPolyCube 4 2) ∧
        tailInfDist 4 3 1 (elemSymmPolyCube 4 2) ≤
          |Polynomial.Chebyshev.chebyshevTildeCoeff 3 2| ∧
        Tendsto eps atTop (𝓝 0) := by
  let h : Ω[Fin 4] → ℝ := fun x ↦ elemSymmPolyCube 4 2 x - 2
  have hh_mem : h ∈ walshLowSubspace 4 3 := by
    rw [mem_walshLowSubspace_iff]
    have hf2 : HasFourierDegreeLE 2 (elemSymmPolyCube 4 2) :=
      mem_walshLowSubspace_iff.mp (elemSymmPolyCube_mem_walshLowSubspace 4 2)
    exact (hf2.mono (by decide)).sub (hasFourierDegreeLE_const 3 2)
  have hh_val : ∀ x : Ω[Fin 4], h x = (rademacherSum 4 x ^ 2 - 4) / 2 - 2 := fun x ↦ by
    dsimp [h]
    rw [elemSymmPolyCube_four_two_eq]
  have hh_false : h (fun _ ↦ false) = 4 := by
    rw [hh_val]
    simp [rademacherSum_def, CommunicationComplexity.boolSign_false]
    norm_num
  have hh_ne : h ≠ 0 := fun hz ↦ by
    have hv := congrFun hz (fun _ ↦ false)
    rw [hh_false, Pi.zero_apply] at hv
    norm_num at hv
  have hnorm_h : ‖h‖ = 4 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, hh_val]
      have hrs : |rademacherSum 4 x| ≤ 4 := by
        rw [rademacherSum_def]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp)
      have hsq : rademacherSum 4 x ^ 2 ≤ 16 := by
        nlinarith [sq_abs (rademacherSum 4 x), abs_nonneg (rademacherSum 4 x)]
      have hnn : 0 ≤ rademacherSum 4 x ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · simpa only [Real.norm_eq_abs, hh_false, abs_of_pos (by norm_num : (0 : ℝ) < 4)] using
        norm_le_pi_norm h (fun _ ↦ false)
  have hinner_h : cubeInner (elemSymmPolyCube 4 2) h = 6 := by
    rw [cubeInner_def]
    simp_rw [show ∀ x : Ω[Fin 4], elemSymmPolyCube 4 2 x * h x =
      ((rademacherSum 4 x ^ 2 - 4) / 2) * ((rademacherSum 4 x ^ 2 - 4) / 2 - 2) from
      fun x ↦ by rw [elemSymmPolyCube_four_two_eq, hh_val],
      cubeExpect_eq_sum_fin4]
    simp only [Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlow : (3 / 2 : ℝ) ≤ tailInfDist 4 3 1 (elemSymmPolyCube 4 2) := by
    have hdiv := cubeInner_div_norm_le_tailInfDist (f := elemSymmPolyCube 4 2) hh_mem hh_ne
    rw [hinner_h, hnorm_h] at hdiv
    linarith
  have hupp : tailInfDist 4 3 1 (elemSymmPolyCube 4 2) ≤ 3 / 2 := by
    refine (tailInfDist_le (r := 1) (f := elemSymmPolyCube 4 2)
      (walshTailSubspace 4 3).zero_mem).trans_eq ?_
    rw [sub_zero, cubeELpNorm_one_eq_sum_fin4]
    simp only [elemSymmPolyCube_four_two_eq, Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdist : tailInfDist 4 3 1 (elemSymmPolyCube 4 2) = 3 / 2 := le_antisymm hupp hlow
  obtain ⟨eps, heps_pos, heps_bnd, heps_lim⟩ :=
    cor_elemSymmPolyCube_asymptotic 3 2 (by decide) (by decide)
  obtain ⟨hlo, hhi⟩ := heps_bnd 4 (by decide)
  exact ⟨abs_chebyshevTildeCoeff_three_two, hdist, by linarith,
    ⟨eps, heps_pos 4 (by decide), hlo, hhi, heps_lim⟩⟩

/-- Active joint non-vacuity witness for `cor_elemSymmPolyCube_asymptotic` at
`(n, k, d) = (4, 3, 1)`. -/
theorem cor_elemSymmPolyCube_four_three_one_witness :
    |Polynomial.Chebyshev.chebyshevTildeCoeff 3 1| = 3 ∧
      tailInfDist 4 3 1 (elemSymmPolyCube 4 1) = 3 / 2 ∧
      0 < tailInfDist 4 3 1 (elemSymmPolyCube 4 1) ∧
      ∃ eps : ℕ → ℝ,
        0 < eps 4 ∧
        |Polynomial.Chebyshev.chebyshevTildeCoeff 3 1| - eps 4 ≤
          tailInfDist 4 3 1 (elemSymmPolyCube 4 1) ∧
        tailInfDist 4 3 1 (elemSymmPolyCube 4 1) ≤
          |Polynomial.Chebyshev.chebyshevTildeCoeff 3 1| ∧
        Tendsto eps atTop (𝓝 0) := by
  let h : Ω[Fin 4] → ℝ := fun x ↦ 28 * rademacherSum 4 x - rademacherSum 4 x ^ 3
  have hh_mem : h ∈ walshLowSubspace 4 3 := by
    rw [mem_walshLowSubspace_iff]
    have hr1 : HasFourierDegreeLE 1 (rademacherSum 4) := hasFourierDegreeLE_rademacherSum 4
    have hr3 : HasFourierDegreeLE 3 (fun x ↦ rademacherSum 4 x ^ 3) := by
      simpa only [show ∀ x : Ω[Fin 4], rademacherSum 4 x ^ 3 =
        (rademacherSum 4 x * rademacherSum 4 x) * rademacherSum 4 x from fun _ ↦ by ring] using
        (hr1.mul hr1).mul hr1
    exact ((hr1.mono (by decide)).smul 28).sub hr3
  have hh_false : h (fun _ ↦ false) = 48 := by
    dsimp [h]
    simp [rademacherSum_def, CommunicationComplexity.boolSign_false]
    norm_num
  have hh_ne : h ≠ 0 := fun hz ↦ by
    have hv := congrFun hz (fun _ ↦ false)
    rw [hh_false, Pi.zero_apply] at hv
    norm_num at hv
  have hnorm_h : ‖h‖ = 48 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have hfin : ∀ a b c d : Bool,
          |28 * rademacherSum 4 ![a, b, c, d] - rademacherSum 4 ![a, b, c, d] ^ 3| ≤ 48 := by
        intro a b c d
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [rademacherSum_def, Fin.sum_univ_four,
            CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true] <;>
          norm_num
      have hx : x = ![x 0, x 1, x 2, x 3] := by
        ext i; fin_cases i <;> rfl
      dsimp [h]
      rw [hx]
      exact hfin (x 0) (x 1) (x 2) (x 3)
    · simpa only [Real.norm_eq_abs, hh_false, abs_of_pos (by norm_num : (0 : ℝ) < 48)] using
        norm_le_pi_norm h (fun _ ↦ false)
  have hinner_h : cubeInner (elemSymmPolyCube 4 1) h = 72 := by
    rw [cubeInner_def, cubeExpect_eq_sum_fin4]
    simp only [h, elemSymmPolyCube_one, Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hlow : (3 / 2 : ℝ) ≤ tailInfDist 4 3 1 (elemSymmPolyCube 4 1) := by
    have hdiv := cubeInner_div_norm_le_tailInfDist (f := elemSymmPolyCube 4 1) hh_mem hh_ne
    rw [hinner_h, hnorm_h] at hdiv
    linarith
  have hupp : tailInfDist 4 3 1 (elemSymmPolyCube 4 1) ≤ 3 / 2 := by
    refine (tailInfDist_le (r := 1) (f := elemSymmPolyCube 4 1)
      (walshTailSubspace 4 3).zero_mem).trans_eq ?_
    rw [sub_zero, cubeELpNorm_one_eq_sum_fin4]
    simp only [elemSymmPolyCube_one, Fintype.sum_bool, rademacherSum_def, Fin.sum_univ_four,
      CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hdist : tailInfDist 4 3 1 (elemSymmPolyCube 4 1) = 3 / 2 := le_antisymm hupp hlow
  obtain ⟨eps, heps_pos, heps_bnd, heps_lim⟩ :=
    cor_elemSymmPolyCube_asymptotic 3 1 (by decide) (by decide)
  obtain ⟨hlo, hhi⟩ := heps_bnd 4 (by decide)
  exact ⟨abs_chebyshevTildeCoeff_three_one, hdist, by linarith,
    ⟨eps, heps_pos 4 (by decide), hlo, hhi, heps_lim⟩⟩

end Witnesses

end BooleanFunction.WalshTail
