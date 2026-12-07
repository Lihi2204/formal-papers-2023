module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import Papers.arxiv_2311_12123.CoulombSpectrum
public import Papers.arxiv_2311_12123.IrregularHitchin
public import TauCeti.Algebra.Lie.GeneralLinear.NilpotentOrbit
public import TauCeti.Algebra.Lie.Sl2.ClebschGordan
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flavour Symmetries, Central Charges, Anomaly Matching, and Free Hypermultiplets

Formalization of flavour symmetry ranks and central charges, the Shapere--Tachikawa relation,
UV/IR conformal central charges $(c, a)$, nilpotent-Higgsing anomaly matching, the
$\mathfrak{sl}_2$ Clebsch--Gordan and Dynkin-index derivation of
$k_{\mathfrak{su}(l_\alpha)}^{\mathrm{NG}}$, Slodowy-slice intersection dimensions for Kleinian
singularities, the decoupled free hypermultiplet count $H_{\mathrm{free}}$, and exact rational
benchmarks on Examples 1--6 from Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v2`).

## Source correspondence (`main.tex`, `arXiv:2311.12123v2`)

- `subsec:hitchin_review` (`eq:hypersurfN`, L264): `typeIIEmptyBWeights_scaling_eq`,
  `erratum_L264_typeII_hypersurface_counterexample`.
- `subsec:ADflavourcc` (`eq:regpuncsymm`, `eq:ShapereTachikawa`, `eq:ksuNfullpunc`,
  `eq:cfullpunc`, L364--430): flavour ranks, flavour central charges, Shapere--Tachikawa, UV
  conformal central charges.
- `subsubsec:IR_anomaly_matching` (`eq:ksulredpunc`, `eq:kGBcont`, L432--530): nilpotent-orbit
  mode count `ngCount`, anomaly matching, Clebsch--Gordan and Dynkin-index derivation of IR levels.
- `subsec:typeIEMCex` (Examples 1--4, L1485--1975) and `subsec:isoex` (Examples 5--6, L2415--2650):
  `example1_centralCharges`--`example6_centralCharges`.
- Section 3.3.3 (L2248--2276): Slodowy-slice intersection dimension
  `finrank_kleinian_slodowy_slice` and $\mathfrak{sl}_4$ witness `kleinian_sl4_witness`.
- `subsec:isofree` (`fig:VariousHiggs`, `eq:GBinL`, `eq:GBinR2`, `eq:GBinR1`, L2966--3123):
  `hFreeFormula`, `hFree_eq_ngCount_diff`, `hFreeFormula_eq_ngPairCount_diff`, and
  `erratum_L3108_missing_abs_counterexample`.

## Source notes (`arXiv:2311.12123v2`)

- L264 (`eq:hypersurfN`): Type II exponent $z^{p-N}$ yields $\Delta[z] = (N-1)/(p-1) \ne (N-1)/p$;
  $z^{p-(N-1)}$ restores $(N-1)/p$ (`erratum_L264_typeII_hypersurface_counterexample`).
- L440: anomaly matching has $-2\,n_{\mathrm{NG}}$, not $+2\,n_{\mathrm{NG}}$
  (`erratum_L440_sign_counterexample`).
- L3108: the summand of $n_{p-1,i}$ omits $+|i - p + 1|$
  (`erratum_L3108_missing_abs_counterexample`).
-/

public section

namespace Papers.arxiv_2311_12123

open LieAlgebra LieAlgebra.SpecialLinear Module
open LinearMap (BilinForm)
open scoped BigOperators

/-! ### 1. Flavour Symmetry Ranks and Central Charges -/

section FlavourSymmetry

/-- Rank of the flavour symmetry algebra $\mathfrak{g}_Y = (\bigoplus_i \mathfrak{u}(l_i)) /
\mathfrak{u}(1)$ attached to a regular puncture partition `Y` (`eq:regpuncsymm`). -/
def regPunctureFlavourRank {N : ℕ} (Y : Nat.Partition N) : ℕ :=
  (Y.parts.toFinset.sum fun i ↦ Y.parts.count i) - 1
theorem regPunctureFlavourRank_def {N : ℕ} (Y : Nat.Partition N) :
    regPunctureFlavourRank Y = (Y.parts.toFinset.sum fun i ↦ Y.parts.count i) - 1 := by rfl

/-- Rank `l_i - 1` of the simple factor $\mathfrak{su}(l_i) \subseteq \mathfrak{g}_Y$. -/
def regPunctureSimpleFactorRank {N : ℕ} (Y : Nat.Partition N) (i : ℕ) : ℕ := Y.parts.count i - 1
theorem regPunctureSimpleFactorRank_def {N : ℕ} (Y : Nat.Partition N) (i : ℕ) :
    regPunctureSimpleFactorRank Y i = Y.parts.count i - 1 := by rfl

/-- The regular puncture flavour rank equals `Y.parts.card - 1`. -/
theorem regPunctureFlavourRank_eq_card_sub_one {N : ℕ} (Y : Nat.Partition N) :
    regPunctureFlavourRank Y = Y.parts.card - 1 := by
  rw [regPunctureFlavourRank_def, Multiset.toFinset_sum_count_eq]

private theorem toFinset_parts_subset_Icc {N : ℕ} (Y : Nat.Partition N) :
    Y.parts.toFinset ⊆ Finset.Icc 1 N := fun _ hi ↦
  Finset.mem_Icc.mpr ⟨Y.parts_pos (Multiset.mem_toFinset.mp hi),
    Nat.Partition.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩

/-- The regular puncture flavour rank written as `(∑_{i=1}^N l_i) - 1`. -/
theorem regPunctureFlavourRank_eq_sum_Icc {N : ℕ} (Y : Nat.Partition N) :
    regPunctureFlavourRank Y = (∑ i ∈ Finset.Icc 1 N, Y.parts.count i) - 1 := by
  rw [regPunctureFlavourRank_def]; congr 1
  exact Finset.sum_subset (toFinset_parts_subset_Icc Y) fun _ _ hi ↦
    Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi)

@[simp] theorem regPunctureFlavourRank_ones (N : ℕ) :
    regPunctureFlavourRank (TauCeti.Nat.Partition.ones N) = N - 1 := by
  rw [regPunctureFlavourRank_eq_card_sub_one, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate]

@[simp] theorem regPunctureFlavourRank_indiscrete (N : ℕ) :
    regPunctureFlavourRank (Nat.Partition.indiscrete N) = 0 := by
  rw [regPunctureFlavourRank_eq_card_sub_one]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simp [Nat.Partition.indiscrete_parts hN.ne']

/-- Rank `N - b + gcd(b, p) - 1` of $\mathfrak{g}_F^{\mathrm{irreg}} =
\mathfrak{u}(N - b) \oplus \mathfrak{u}(1)^{m - 1}$. -/
def irregFlavourRank (p b N : ℕ) : ℕ := N - b + Nat.gcd b p - 1
theorem irregFlavourRank_def (p b N : ℕ) :
    irregFlavourRank p b N = N - b + Nat.gcd b p - 1 := by rfl

/-- Total manifest flavour symmetry rank $\mathrm{rk}(\mathfrak{g}_F^{\mathrm{irreg}}) +
\mathrm{rk}(\mathfrak{g}_Y)$ of $D_p^b(\mathfrak{sl}_N, [Y])$. -/
def manifestFlavourRank (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  irregFlavourRank p b N + regPunctureFlavourRank Y
theorem manifestFlavourRank_def (p b N : ℕ) (Y : Nat.Partition N) :
    manifestFlavourRank p b N Y = irregFlavourRank p b N + regPunctureFlavourRank Y := by rfl

/-- Type I specialization (`b = N`) of `irregFlavourRank`. -/
theorem irregFlavourRank_typeI (p N : ℕ) :
    irregFlavourRank p N N = Nat.gcd N p - 1 := by simp [irregFlavourRank_def]

/-- Type II specialization (`b = N - 1`, `1 ≤ N`) of `irregFlavourRank`. -/
theorem irregFlavourRank_typeII (p N : ℕ) (hN : 1 ≤ N) :
    irregFlavourRank p (N - 1) N = Nat.gcd (N - 1) p := by rw [irregFlavourRank_def]; omega

/-- Irregular flavour rank in terms of `IrregularHitchinDatum` (`m = gcd b p`). -/
theorem irregFlavourRank_datum {N : ℕ} (d : IrregularHitchinDatum N) :
    irregFlavourRank d.p d.b N = N - d.b + d.m - 1 := by rw [irregFlavourRank_def, d.gcd_b_p]

/-- Manifest flavour rank for a maximal regular puncture `[1^N]`. -/
theorem manifestFlavourRank_ones (p b N : ℕ) :
    manifestFlavourRank p b N (TauCeti.Nat.Partition.ones N) = irregFlavourRank p b N + (N - 1) :=
  by rw [manifestFlavourRank_def, regPunctureFlavourRank_ones]

/-- Manifest flavour rank for a Type I theory with maximal regular puncture. -/
theorem manifestFlavourRank_typeI_ones (p N : ℕ) :
    manifestFlavourRank p N N (TauCeti.Nat.Partition.ones N) = Nat.gcd N p - 1 + (N - 1) := by
  rw [manifestFlavourRank_ones, irregFlavourRank_typeI]

/-- Manifest flavour rank for a Type II theory (`1 ≤ N`) with maximal regular puncture. -/
theorem manifestFlavourRank_typeII_ones (p N : ℕ) (hN : 1 ≤ N) :
    manifestFlavourRank p (N - 1) N (TauCeti.Nat.Partition.ones N) =
      Nat.gcd (N - 1) p + (N - 1) := by
  rw [manifestFlavourRank_ones, irregFlavourRank_typeII p N hN]

/-- Flavour central charge $k_{\mathfrak{su}(N - b)} = 2((N - b) + b / p)$ of
$\mathfrak{su}(N - b) \subset \mathfrak{g}_F^{\mathrm{irreg}}$. -/
def flavourCentralChargeIrreg (p b N : ℕ) : ℚ := 2 * (((N - b : ℕ) : ℚ) + (b : ℚ) / (p : ℚ))
theorem flavourCentralChargeIrreg_def (p b N : ℕ) :
    flavourCentralChargeIrreg p b N = 2 * (((N - b : ℕ) : ℚ) + (b : ℚ) / (p : ℚ)) := by rfl

/-- UV flavour central charge $k_{\mathfrak{su}(N)}^{\mathrm{UV}} = 2(N - b / p)$ of the maximal
regular puncture symmetry $\mathfrak{su}(N)$ (`eq:ksuNfullpunc`). -/
def flavourCentralChargeUV (p b N : ℕ) : ℚ := 2 * ((N : ℚ) - (b : ℚ) / (p : ℚ))
theorem flavourCentralChargeUV_def (p b N : ℕ) :
    flavourCentralChargeUV p b N = 2 * ((N : ℚ) - (b : ℚ) / (p : ℚ)) := by rfl

private theorem datum_b_div_p {N : ℕ} (d : IrregularHitchinDatum N) :
    (d.b : ℚ) / (d.p : ℚ) = (d.n : ℚ) / ((d.n : ℚ) + (d.k : ℚ)) := by
  have hm : (d.m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.hm.ne'
  have hqeq : (d.q : ℚ) = (d.n : ℚ) + (d.k : ℚ) := by
    exact_mod_cast (d.q_coe_eq_qInt.trans d.qInt_def)
  rw [IrregularHitchinDatum.b_def, IrregularHitchinDatum.p_def, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hm, hqeq]

/-- Equivalence of `flavourCentralChargeIrreg` with $2(N - b + n / (n + k))$ on a datum. -/
theorem flavourCentralChargeIrreg_eq_datum {N : ℕ} (d : IrregularHitchinDatum N) :
    flavourCentralChargeIrreg d.p d.b N =
      2 * (((N : ℚ) - (d.b : ℚ)) + (d.n : ℚ) / ((d.n : ℚ) + (d.k : ℚ))) := by
  rw [flavourCentralChargeIrreg_def, Nat.cast_sub d.b_le, datum_b_div_p]

/-- Equivalence of `flavourCentralChargeUV` with $2(N - n / (n + k))$ (`eq:ksuNfullpunc`). -/
theorem flavourCentralChargeUV_eq_datum {N : ℕ} (d : IrregularHitchinDatum N) :
    flavourCentralChargeUV d.p d.b N = 2 * ((N : ℚ) - (d.n : ℚ) / ((d.n : ℚ) + (d.k : ℚ))) := by
  rw [flavourCentralChargeUV_def, datum_b_div_p]

/-- Type I specialization (`b = N`, `p ≠ 0`) of `flavourCentralChargeUV`: $2(p - 1) N / p$. -/
theorem flavourCentralChargeUV_typeI {p : ℕ} (hp : p ≠ 0) (N : ℕ) :
    flavourCentralChargeUV p N N = 2 * (((p : ℚ) - 1) * (N : ℚ) / (p : ℚ)) := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [flavourCentralChargeUV_def]; field_simp

end FlavourSymmetry

/-! ### 2. Shapere--Tachikawa, $\Delta_{\max}$, and UV/IR Central Charges $(c, a)$ -/

section ConformalCentralCharges

/-- Shapere--Tachikawa combination $2a - c = \frac{1}{4}\sum_{\Delta \in S}(2\Delta - 1)$
(`eq:ShapereTachikawa`). -/
def shapereTachikawa (S : Multiset ℚ) : ℚ := (1 / 4 : ℚ) * (S.map fun Δ ↦ 2 * Δ - 1).sum
theorem shapereTachikawa_def (S : Multiset ℚ) :
    shapereTachikawa S = (1 / 4 : ℚ) * (S.map fun Δ ↦ 2 * Δ - 1).sum := by rfl

@[simp] theorem shapereTachikawa_zero : shapereTachikawa 0 = 0 := by simp [shapereTachikawa_def]

@[simp] theorem shapereTachikawa_singleton (Δ : ℚ) : shapereTachikawa {Δ} = (2 * Δ - 1) / 4 := by
  rw [shapereTachikawa_def, Multiset.map_singleton, Multiset.sum_singleton]; ring

/-- Additivity of the Shapere--Tachikawa combination under multiset union of spectra. -/
theorem shapereTachikawa_add (S₁ S₂ : Multiset ℚ) :
    shapereTachikawa (S₁ + S₂) = shapereTachikawa S₁ + shapereTachikawa S₂ := by
  rw [shapereTachikawa_def, shapereTachikawa_def, shapereTachikawa_def,
    Multiset.map_add, Multiset.sum_add, mul_add]

/-- A 4d $\mathcal{N}=2$ $\mathfrak{su}(r)$ vector multiplet has Coulomb branch operator dimensions
$\{2, \dots, r\}$ whose Shapere--Tachikawa sum equals $(r^2 - 1) / 4 = 2 a_{\mathrm{vec}} -
c_{\mathrm{vec}}$. -/
theorem shapereTachikawa_vectorMultiplet {r : ℕ} (hr : 1 ≤ r) :
    shapereTachikawa ((Finset.Icc 2 r).val.map Nat.cast) = ((r : ℚ) ^ 2 - 1) / 4 ∧
      2 * (5 * ((r : ℚ) ^ 2 - 1) / 24) - ((r : ℚ) ^ 2 - 1) / 6 = ((r : ℚ) ^ 2 - 1) / 4 := by
  refine ⟨?_, by ring⟩
  rw [shapereTachikawa_def, Multiset.map_map]
  change (1 / 4 : ℚ) * ∑ d ∈ Finset.Icc 2 r, (2 * (d : ℚ) - 1) = ((r : ℚ) ^ 2 - 1) / 4
  have hsum : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ Finset.Icc 2 n, (2 * (d : ℚ) - 1) = (n : ℚ) ^ 2 - 1 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [show Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one]; ring
  rw [hsum r hr]; ring

/-- Maximal Coulomb branch scaling dimension $\Delta_{\max} = N - b / p$ for `[1^N]`. -/
def deltaMaxUV (p b N : ℕ) : ℚ := (N : ℚ) - (b : ℚ) / (p : ℚ)
theorem deltaMaxUV_def (p b N : ℕ) : deltaMaxUV p b N = (N : ℚ) - (b : ℚ) / (p : ℚ) := by rfl

/-- When `1 < p` and `p < N * p - b`, `deltaMaxUV p b N` belongs to the Coulomb branch spectrum of
$D_p^b(\mathfrak{sl}_N, [1^N])$. -/
theorem mem_coulombSpectrum_deltaMaxUV {p b N : ℕ} (hp : 1 < p) (hgt : p < N * p - b) :
    deltaMaxUV p b N ∈ coulombSpectrum p b N (TauCeti.Nat.Partition.ones N) := by
  have hN2 : 2 ≤ N := by
    by_contra hlt; have := Nat.mul_le_mul_right p (by omega : N ≤ 1); omega
  have hpair : (N, 1) ∈ coulombPairs p b N (TauCeti.Nat.Partition.ones N) := by
    rw [mem_coulombPairs, boxesUpToCol_ones]
    exact ⟨hN2, le_rfl, le_rfl, hp, by simp, by simpa using hgt⟩
  rw [coulombSpectrum_def, Multiset.mem_coe, List.mem_map]
  refine ⟨(N, 1), hpair, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [deltaMaxUV_def, Nat.cast_sub (by omega : 1 * b ≤ N * p), Nat.cast_mul, Nat.cast_mul,
    Nat.cast_one, one_mul]; field_simp

/-- Every Coulomb branch operator scaling dimension of $D_p^b(\mathfrak{sl}_N, [Y])$ (`0 < p`) is
bounded above by `deltaMaxUV p b N`. -/
theorem le_deltaMaxUV_of_mem_coulombSpectrum {p b N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    {Δ : ℚ} (hΔ : Δ ∈ coulombSpectrum p b N Y) : Δ ≤ deltaMaxUV p b N := by
  rw [coulombSpectrum_def, Multiset.mem_coe, List.mem_map] at hΔ
  rcases hΔ with ⟨⟨i, k⟩, hmem, rfl⟩
  rcases mem_coulombPairs.mp hmem with ⟨_, hiN, hk1, _, _, hgt⟩
  have hppos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  rw [deltaMaxUV_def, Nat.cast_sub (by omega : k * b ≤ i * p), Nat.cast_mul, Nat.cast_mul,
    div_le_iff₀ hppos, sub_mul, div_mul_cancel₀ _ hppos.ne']
  have : (i : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hiN
  have : (1 : ℚ) ≤ (k : ℚ) := Nat.cast_le.mpr hk1
  have : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
  nlinarith

/-- UV conformal central charge $c$ for $D_p^b(\mathfrak{sl}_N, [1^N])$ (`eq:cfullpunc`). -/
def cCentralChargeUV (p b N : ℕ) : ℚ :=
  ((2 * adRank p b N (TauCeti.Nat.Partition.ones N) +
    manifestFlavourRank p b N (TauCeti.Nat.Partition.ones N) : ℕ) : ℚ) *
      deltaMaxUV p b N / 12 + (adRank p b N (TauCeti.Nat.Partition.ones N) : ℚ) / 6
theorem cCentralChargeUV_def (p b N : ℕ) :
    cCentralChargeUV p b N =
      ((2 * adRank p b N (TauCeti.Nat.Partition.ones N) +
        manifestFlavourRank p b N (TauCeti.Nat.Partition.ones N) : ℕ) : ℚ) *
          deltaMaxUV p b N / 12 + (adRank p b N (TauCeti.Nat.Partition.ones N) : ℚ) / 6 := by rfl

/-- UV conformal central charge $a$ from `cCentralChargeUV` and `shapereTachikawa`. -/
def aCentralChargeUV (p b N : ℕ) : ℚ :=
  (cCentralChargeUV p b N +
    shapereTachikawa (coulombSpectrum p b N (TauCeti.Nat.Partition.ones N))) / 2
theorem aCentralChargeUV_def (p b N : ℕ) :
    aCentralChargeUV p b N = (cCentralChargeUV p b N +
      shapereTachikawa (coulombSpectrum p b N (TauCeti.Nat.Partition.ones N))) / 2 := by rfl

/-- UV central charges satisfy the Shapere--Tachikawa relation. -/
theorem two_mul_aUV_sub_cUV (p b N : ℕ) :
    2 * aCentralChargeUV p b N - cCentralChargeUV p b N =
      shapereTachikawa (coulombSpectrum p b N (TauCeti.Nat.Partition.ones N)) := by
  rw [aCentralChargeUV_def]; ring

/-- Number of Nambu--Goldstone free hypermultiplets $\frac{1}{2}(N^2 - \sum_i s_i^2)$ produced
by nilpotent Higgsing $[1^N] \to [Y]$, where ${}^t Y = [s_1, s_2, \dots]$. -/
def ngCount {N : ℕ} (Y : Nat.Partition N) : ℕ := (N ^ 2 - (Y.conjugate.parts.map (· ^ 2)).sum) / 2
theorem ngCount_def {N : ℕ} (Y : Nat.Partition N) :
    ngCount Y = (N ^ 2 - (Y.conjugate.parts.map (· ^ 2)).sum) / 2 := by rfl

private theorem sq_sub_self_eq_mul_pred (N : ℕ) : N ^ 2 - N = N * (N - 1) := by
  cases N with | zero => rfl | succ n => rw [sq, Nat.mul_succ, Nat.add_sub_cancel]; simp

private theorem sum_sq_le_sq_sum (s : Multiset ℕ) : (s.map (· ^ 2)).sum ≤ s.sum ^ 2 := by
  refine Multiset.induction_on s (by simp) fun a s ih ↦ ?_
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have h : (a + s.sum) ^ 2 = a ^ 2 + 2 * a * s.sum + s.sum ^ 2 := by ring
  omega

private theorem sum_sq_conjugate_parts_le_sq {N : ℕ} (Y : Nat.Partition N) :
    (Y.conjugate.parts.map (· ^ 2)).sum ≤ N ^ 2 := by
  simpa only [Y.conjugate.parts_sum] using sum_sq_le_sq_sum Y.conjugate.parts

/-- `N ^ 2 - ∑ s_i ^ 2` is always even. -/
theorem even_sq_sub_sum_sq_conjugate_parts {N : ℕ} (Y : Nat.Partition N) :
    2 ∣ N ^ 2 - (Y.conjugate.parts.map (· ^ 2)).sum := by
  have hle := sum_sq_conjugate_parts_le_sq Y
  have hcol := Y.sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two
  rcases (sq_sub_self_eq_mul_pred N ▸ (Nat.even_mul_pred_self N).two_dvd) with ⟨m, hm⟩
  exact ⟨m - ∑ k ∈ Finset.range N, (Y.parts.filter (k < ·)).card.choose 2, by omega⟩

/-- Exact additive identity `2 * ngCount Y + ∑ s_i ^ 2 = N ^ 2` without truncated division. -/
theorem two_mul_ngCount_add_sum_sq_conjugate_parts {N : ℕ} (Y : Nat.Partition N) :
    2 * ngCount Y + (Y.conjugate.parts.map (· ^ 2)).sum = N ^ 2 := by
  rw [ngCount_def, Nat.mul_div_cancel' (even_sq_sub_sum_sq_conjugate_parts Y)]
  exact Nat.sub_add_cancel (sum_sq_conjugate_parts_le_sq Y)

/-- Computable column-sum formula for `ngCount Y`. -/
theorem ngCount_eq_sum_range {N : ℕ} (Y : Nat.Partition N) :
    ngCount Y = (N ^ 2 - ∑ k ∈ Finset.range N, (Y.parts.filter (k < ·)).card ^ 2) / 2 := by
  rw [ngCount_def, Y.sum_map_conjugate_parts (· ^ 2) (by norm_num)
    (fun _ ↦ Nat.Partition.le_of_mem_parts)]

@[simp] theorem ngCount_ones (N : ℕ) : ngCount (TauCeti.Nat.Partition.ones N) = 0 := by
  rw [ngCount_eq_sum_range]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [Finset.sum_eq_single 0
      (fun k _ hk ↦ by
        have hflt : (Multiset.replicate N 1).filter (k < ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; omega
        simp [TauCeti.Nat.Partition.ones_parts, hflt])
      (fun h0 ↦ absurd (Finset.mem_range.mpr hN) h0),
      Nat.Partition.filter_pos_parts, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate,
      Nat.sub_self, Nat.zero_div]

@[simp] theorem ngCount_indiscrete (N : ℕ) :
    ngCount (Nat.Partition.indiscrete N) = N * (N - 1) / 2 := by
  rw [ngCount_def, (Nat.Partition.sum_sq_conjugate_parts_eq_self_iff _).mpr rfl,
    sq_sub_self_eq_mul_pred]

private theorem sum_sq_conjugate_eq_of_parts_eq {m n : ℕ} {μ : Nat.Partition m}
    {ν : Nat.Partition n} (h : μ.parts = ν.parts) :
    (μ.conjugate.parts.map (· ^ 2)).sum = (ν.conjugate.parts.map (· ^ 2)).sum := by
  rw [μ.sum_map_conjugate_parts (· ^ 2) (by norm_num)
      (fun _ hi ↦ (Nat.Partition.le_of_mem_parts hi).trans (le_max_left m n)),
    ν.sum_map_conjugate_parts (· ^ 2) (by norm_num)
      (fun _ hi ↦ (Nat.Partition.le_of_mem_parts hi).trans (le_max_right m n)), h]

/-- **Nilpotent-orbit dimension bridge**: for any nilpotent matrix
$x \in \mathfrak{sl}_N(\mathbb{C})$ (`1 ≤ N`) with Jordan partition `Y`, twice `ngCount Y` equals
the complex dimension of the adjoint orbit tangent space $[\mathfrak{sl}_N(\mathbb{C}), x]$. -/
theorem two_mul_ngCount_eq_finrank_range_ad_sl {N : ℕ} (hN : 1 ≤ N) (Y : Nat.Partition N)
    (x : sl (Fin N) ℂ) (hx : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)))
    (hY : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)) hx).parts = Y.parts) :
    2 * ngCount Y = finrank ℂ (LinearMap.range (ad ℂ (sl (Fin N) ℂ) x)) := by
  have hcard : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  have horb := TauCeti.finrank_range_ad_sl_add_sum_sq_conjugate_parts hcard x hx
  rw [Fintype.card_fin, sum_sq_conjugate_eq_of_parts_eq hY] at horb
  have hng := two_mul_ngCount_add_sum_sq_conjugate_parts Y; omega

/-- IR conformal central charge $a_{\mathrm{IR}}$ for $D_p^b(\mathfrak{sl}_N, [Y])$ via
Shapere--Tachikawa and nilpotent-Higgsing anomaly matching. -/
def aCentralChargeIR (p b N : ℕ) (Y : Nat.Partition N) : ℚ :=
  shapereTachikawa (coulombSpectrum p b N Y) -
    (aCentralChargeUV p b N - cCentralChargeUV p b N) - (ngCount Y : ℚ) / 24
theorem aCentralChargeIR_def (p b N : ℕ) (Y : Nat.Partition N) :
    aCentralChargeIR p b N Y = shapereTachikawa (coulombSpectrum p b N Y) -
      (aCentralChargeUV p b N - cCentralChargeUV p b N) - (ngCount Y : ℚ) / 24 := by rfl

/-- IR conformal central charge $c_{\mathrm{IR}}$ for $D_p^b(\mathfrak{sl}_N, [Y])$ via
Shapere--Tachikawa and nilpotent-Higgsing anomaly matching. -/
def cCentralChargeIR (p b N : ℕ) (Y : Nat.Partition N) : ℚ :=
  shapereTachikawa (coulombSpectrum p b N Y) -
    2 * (aCentralChargeUV p b N - cCentralChargeUV p b N) - (ngCount Y : ℚ) / 12
theorem cCentralChargeIR_def (p b N : ℕ) (Y : Nat.Partition N) :
    cCentralChargeIR p b N Y = shapereTachikawa (coulombSpectrum p b N Y) -
      2 * (aCentralChargeUV p b N - cCentralChargeUV p b N) - (ngCount Y : ℚ) / 12 := by rfl

/-- IR central charges satisfy the Shapere--Tachikawa relation. -/
theorem two_mul_aIR_sub_cIR (p b N : ℕ) (Y : Nat.Partition N) :
    2 * aCentralChargeIR p b N Y - cCentralChargeIR p b N Y =
      shapereTachikawa (coulombSpectrum p b N Y) := by
  rw [aCentralChargeIR_def, cCentralChargeIR_def]; ring

/-- Exact difference $a_{\mathrm{IR}} - c_{\mathrm{IR}} = a_{\mathrm{UV}} - c_{\mathrm{UV}} +
n_{\mathrm{NG}} / 24$. -/
theorem aIR_sub_cIR_eq (p b N : ℕ) (Y : Nat.Partition N) :
    aCentralChargeIR p b N Y - cCentralChargeIR p b N Y =
      (aCentralChargeUV p b N - cCentralChargeUV p b N) + (ngCount Y : ℚ) / 24 := by
  rw [aCentralChargeIR_def, cCentralChargeIR_def]; ring

/-- For the maximal puncture `[1^N]`, `aCentralChargeIR` recovers `aCentralChargeUV`. -/
@[simp] theorem aCentralChargeIR_ones (p b N : ℕ) :
    aCentralChargeIR p b N (TauCeti.Nat.Partition.ones N) = aCentralChargeUV p b N := by
  rw [aCentralChargeIR_def, ngCount_ones, Nat.cast_zero, zero_div, sub_zero,
    ← two_mul_aUV_sub_cUV]; ring

/-- For the maximal puncture `[1^N]`, `cCentralChargeIR` recovers `cCentralChargeUV`. -/
@[simp] theorem cCentralChargeIR_ones (p b N : ℕ) :
    cCentralChargeIR p b N (TauCeti.Nat.Partition.ones N) = cCentralChargeUV p b N := by
  rw [cCentralChargeIR_def, ngCount_ones, Nat.cast_zero, zero_div, sub_zero,
    ← two_mul_aUV_sub_cUV]; ring

/-- **Anomaly matching for nilpotent Higgsing** (repaired sign):
$48(a^{\mathrm{UV}} - c^{\mathrm{UV}}) = 48(a^{\mathrm{IR}} - c^{\mathrm{IR}}) -
2\,n_{\mathrm{NG}}(Y)$, reflecting $48(a_{\mathrm{free}} - c_{\mathrm{free}}) = -2$ per free
hypermultiplet. -/
theorem anomalyMatching_repaired (p b N : ℕ) (Y : Nat.Partition N) :
    48 * (aCentralChargeUV p b N - cCentralChargeUV p b N) =
      48 * (aCentralChargeIR p b N Y - cCentralChargeIR p b N Y) - 2 * (ngCount Y : ℚ) := by
  rw [aIR_sub_cIR_eq]; ring

end ConformalCentralCharges

/-! ### 3. $\mathfrak{sl}_2$ Clebsch--Gordan, Dynkin Indices, and Flavour Central Charges -/

section ClebschGordanAndDynkin

/-- Number of Nambu--Goldstone modes $n_{i,j} = \frac{(i + j - |i - j|)(i + j - 2 + |i - j|)}{8}$
arising from the $\mathfrak{sl}_2$ tensor product $V_{(i-1)/2} \otimes V_{(j-1)/2}$. -/
def ngPairCount (i j : ℕ) : ℚ :=
  (((i : ℤ) + (j : ℤ) - |(i : ℤ) - (j : ℤ)|) *
    ((i : ℤ) + (j : ℤ) - 2 + |(i : ℤ) - (j : ℤ)|) : ℤ) / 8
theorem ngPairCount_def (i j : ℕ) :
    ngPairCount i j = (((i : ℤ) + (j : ℤ) - |(i : ℤ) - (j : ℤ)|) *
      ((i : ℤ) + (j : ℤ) - 2 + |(i : ℤ) - (j : ℤ)|) : ℤ) / 8 := by rfl

/-- Closed form `ngPairCount i j = min(i, j) * (max(i, j) - 1) / 2` for positive `i, j`. -/
theorem ngPairCount_eq_min_max {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ngPairCount i j = ((min i j * (max i j - 1) : ℕ) : ℚ) / 2 := by
  rw [ngPairCount_def]
  rcases le_total i j with hij | hji
  · rw [show |(i : ℤ) - (j : ℤ)| = (j : ℤ) - (i : ℤ) by rw [abs_of_nonpos (by omega)]; ring,
      min_eq_left hij, max_eq_right hij, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  · rw [abs_of_nonneg (by omega : 0 ≤ (i : ℤ) - (j : ℤ)), min_eq_right hji, max_eq_left hji,
      Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring

/-- Symmetry `ngPairCount i j = ngPairCount j i`. -/
theorem ngPairCount_comm (i j : ℕ) : ngPairCount i j = ngPairCount j i := by
  rw [ngPairCount_def, ngPairCount_def, abs_sub_comm]; push_cast; ring

/-- Diagonal value `ngPairCount i i = i * (i - 1) / 2`. -/
theorem ngPairCount_diag (i : ℕ) : ngPairCount i i = (i : ℚ) * ((i : ℚ) - 1) / 2 := by
  rw [ngPairCount_def, sub_self, abs_zero]; push_cast; ring

/-- Right-unit specialization `ngPairCount i 1 = (i - 1) / 2` for `1 ≤ i`. -/
theorem ngPairCount_one_right {i : ℕ} (hi : 1 ≤ i) : ngPairCount i 1 = ((i : ℚ) - 1) / 2 := by
  rw [ngPairCount_eq_min_max hi le_rfl, min_eq_right hi, max_eq_left hi, one_mul, Nat.cast_sub hi]
  push_cast; ring

/-- Left-unit specialization `ngPairCount 1 j = (j - 1) / 2` for `1 ≤ j`. -/
theorem ngPairCount_one_left {j : ℕ} (hj : 1 ≤ j) : ngPairCount 1 j = ((j : ℚ) - 1) / 2 := by
  rw [ngPairCount_comm, ngPairCount_one_right hj]

@[simp] theorem ngPairCount_one_one : ngPairCount 1 1 = 0 := by rw [ngPairCount_diag]; norm_num

/-- **$\mathfrak{sl}_2$ Clebsch--Gordan derivation of $n_{i,j}$**: summing `(dim(V_k) - 1) / 2`
over the irreducible Clebsch--Gordan summands `TauCeti.Sl2Std.cgSummand ℂ (i - 1) (j - 1) k`
reproduces `ngPairCount i j`. -/
theorem ngPairCount_eq_sum_finrank_cgSummand {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (∑ k : Fin (min (i - 1) (j - 1) + 1),
      ((finrank ℂ (TauCeti.Sl2Std.cgSummand ℂ (i - 1) (j - 1) k) : ℚ) - 1) / 2) =
      ngPairCount i j := by
  have hterm : ∀ k : Fin (min (i - 1) (j - 1) + 1),
      ((finrank ℂ (TauCeti.Sl2Std.cgSummand ℂ (i - 1) (j - 1) k) : ℚ) - 1) / 2 =
        (((i - 1 : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) - 2 * ((k : ℕ) : ℚ)) / 2 := fun k ↦ by
    rw [TauCeti.Sl2Std.finrank_cgSummand]
    have hk : 2 * (k : ℕ) ≤ (i - 1) + (j - 1) := by have := k.isLt; omega
    rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_add, Nat.cast_mul]; push_cast; ring
  have hsum : ∀ n : ℕ, ∀ A : ℚ,
      ∑ k ∈ Finset.range n, (A - 2 * (k : ℚ)) / 2 = (n : ℚ) * (A - ((n : ℚ) - 1)) / 2 := by
    intro n A; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (((i - 1 : ℕ) : ℚ) + ((j - 1 : ℕ) : ℚ) - 2 * (k : ℚ)) / 2),
    hsum, ngPairCount_eq_min_max hi hj, show min (i - 1) (j - 1) + 1 = min i j by omega,
    Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ max i j), Nat.cast_sub hi, Nat.cast_sub hj]
  have hsum_mmq : (min i j : ℚ) + (max i j : ℚ) = (i : ℚ) + (j : ℚ) := by
    exact_mod_cast min_add_max i j
  push_cast; linear_combination (min i j : ℚ) * hsum_mmq.symm / 2

private def blockMatEquiv (α l : ℕ) : Fin l × Fin α ≃ Fin (α * l) :=
  (Equiv.prodComm (Fin l) (Fin α)).trans finProdFinEquiv
private def blockMat (α l : ℕ) (A : Matrix (Fin l) (Fin l) ℂ) :
    Matrix (Fin (α * l)) (Fin (α * l)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (blockMatEquiv α l) (Matrix.blockDiagonal fun _ : Fin α ↦ A)

private theorem trace_blockMat (α l : ℕ) (A : Matrix (Fin l) (Fin l) ℂ) :
    (blockMat α l A).trace = (α : ℂ) * A.trace := by
  rw [blockMat, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  change ∑ k : Fin (α * l),
    Matrix.blockDiagonal (fun _ : Fin α ↦ A) ((blockMatEquiv α l).symm k)
      ((blockMatEquiv α l).symm k) = (α : ℂ) * A.trace
  rw [Equiv.sum_comp (blockMatEquiv α l).symm
    (fun p ↦ Matrix.blockDiagonal (fun _ : Fin α ↦ A) p p)]
  simp only [Fintype.sum_prod_type, Matrix.blockDiagonal_apply_eq]
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The block-diagonal Lie algebra homomorphism $\mathfrak{sl}_l(\mathbb{C}) \hookrightarrow
\mathfrak{sl}_{\alpha l}(\mathbb{C})$ embedding `X` as `α` identical diagonal copies. -/
def blockSlEmbedding (α l : ℕ) : sl (Fin l) ℂ →ₗ⁅ℂ⁆ sl (Fin (α * l)) ℂ where
  toFun X := ⟨blockMat α l X.1, by rw [mem_sl_iff, trace_blockMat, mem_sl_iff.mp X.2, mul_zero]⟩
  map_add' X Y := Subtype.ext <| by
    change blockMat α l (X.1 + Y.1) = blockMat α l X.1 + blockMat α l Y.1
    rw [blockMat, blockMat, blockMat, ← map_add, ← Matrix.blockDiagonal_add]; rfl
  map_smul' c X := Subtype.ext <| by
    change blockMat α l (c • X.1) = c • blockMat α l X.1
    rw [blockMat, blockMat, ← map_smul, ← Matrix.blockDiagonal_smul]; rfl
  map_lie' {X Y} := Subtype.ext <| by
    change blockMat α l (X.1 * Y.1 - Y.1 * X.1) =
      blockMat α l X.1 * blockMat α l Y.1 - blockMat α l Y.1 * blockMat α l X.1
    rw [blockMat, blockMat, blockMat, ← map_mul, ← map_mul, ← map_sub,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_sub]; rfl

/-- Underlying matrix of `blockSlEmbedding α l X`. -/
theorem val_blockSlEmbedding (α l : ℕ) (X : sl (Fin l) ℂ) :
    (blockSlEmbedding α l X : Matrix (Fin (α * l)) (Fin (α * l)) ℂ) =
      Matrix.reindex ((Equiv.prodComm (Fin l) (Fin α)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin l) (Fin α)).trans finProdFinEquiv)
        (Matrix.blockDiagonal fun _ : Fin α ↦ X.1) := by rfl

/-- **Block-diagonal embedding index**: `blockSlEmbedding α l` has trace-form ratio `α`. -/
theorem hasFormRatio_blockSlEmbedding (α l : ℕ) :
    (blockSlEmbedding α l).HasFormRatio
      (traceBilinForm (Fin l) ℂ) (traceBilinForm (Fin (α * l)) ℂ) (α : ℂ) := by
  rw [LieHom.hasFormRatio_def]; intro X Y; rw [traceBilinForm_apply, traceBilinForm_apply]
  change (blockMat α l X.1 * blockMat α l Y.1).trace = (α : ℂ) * (X.1 * Y.1).trace
  rw [show blockMat α l X.1 * blockMat α l Y.1 = blockMat α l (X.1 * Y.1) by
    rw [blockMat, blockMat, blockMat, ← map_mul, Matrix.blockDiagonal_mul], trace_blockMat]

/-- Composition of `blockSlEmbedding α l` with the corner embedding into
$\mathfrak{sl}_N(\mathbb{C})$ when `α * l ≤ N`, realizing
$\mathfrak{su}(l_\alpha) \hookrightarrow \mathfrak{su}(N)$. -/
def blockSlEmbeddingInto (α l N : ℕ) (hαl : α * l ≤ N) : sl (Fin l) ℂ →ₗ⁅ℂ⁆ sl (Fin N) ℂ :=
  (slEmbedding ℂ (Fin.castLEEmb hαl)).comp (blockSlEmbedding α l)
theorem blockSlEmbeddingInto_def (α l N : ℕ) (hαl : α * l ≤ N) :
    blockSlEmbeddingInto α l N hαl =
      (slEmbedding ℂ (Fin.castLEEmb hαl)).comp (blockSlEmbedding α l) := by rfl

/-- **Embedding index $I_{\mathfrak{su}(l_\alpha) \hookrightarrow \mathfrak{su}(N)} = \alpha$**:
the flavour subalgebra embedding `blockSlEmbeddingInto α l N hαl` has trace-form ratio `α`. -/
theorem hasFormRatio_blockSlEmbeddingInto (α l N : ℕ) (hαl : α * l ≤ N) :
    (blockSlEmbeddingInto α l N hαl).HasFormRatio
      (traceBilinForm (Fin l) ℂ) (traceBilinForm (Fin N) ℂ) (α : ℂ) := by
  rw [blockSlEmbeddingInto_def]
  simpa only [one_mul] using
    (hasFormRatio_slEmbedding ℂ (Fin.castLEEmb hαl)).comp (hasFormRatio_blockSlEmbedding α l)

/-- Physics-normalized invariant bilinear form `2 • traceBilinForm (Fin l) ℂ` on
$\mathfrak{sl}_l(\mathbb{C})$, under which $T(\mathrm{fund}) = 1/2$ and $T(\mathrm{adj}) = l$. -/
def normalizedTraceForm (l : ℕ) : BilinForm ℂ (sl (Fin l) ℂ) := (2 : ℂ) • traceBilinForm (Fin l) ℂ
theorem normalizedTraceForm_def (l : ℕ) :
    normalizedTraceForm l = (2 : ℂ) • traceBilinForm (Fin l) ℂ := by rfl

/-- The fundamental representation $\mathfrak{sl}_l(\mathbb{C}) \to \mathrm{End}_{\mathbb{C}}
(\mathbb{C}^l)$. -/
def slFundRep (l : ℕ) : sl (Fin l) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin l → ℂ) :=
  (Matrix.toLinAlgEquiv'.toAlgHom.toLieHom).comp (sl (Fin l) ℂ).incl
theorem slFundRep_def (l : ℕ) :
    slFundRep l = (Matrix.toLinAlgEquiv'.toAlgHom.toLieHom).comp (sl (Fin l) ℂ).incl := by rfl

/-- Dynkin index of the singlet representation: $T_{\mathfrak{su}(l)}(\mathrm{sing}) = 0$. -/
theorem hasFormRatio_trivial_normalizedTraceForm (l : ℕ) :
    (0 : sl (Fin l) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ℂ).HasFormRatio
      (normalizedTraceForm l) (BilinForm.endTraceForm ℂ ℂ) 0 :=
  LieHom.hasFormRatio_zero _ _

/-- Dynkin index of the fundamental representation: $T_{\mathfrak{su}(l)}(\mathrm{fund}) = 1/2$. -/
theorem hasFormRatio_slFundRep_normalizedTraceForm (l : ℕ) :
    (slFundRep l).HasFormRatio
      (normalizedTraceForm l) (BilinForm.endTraceForm ℂ (Fin l → ℂ)) (1 / 2 : ℂ) := by
  rw [LieHom.hasFormRatio_def]; intro X Y
  rw [normalizedTraceForm_def, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    BilinForm.endTraceForm_apply]
  change LinearMap.trace ℂ (Fin l → ℂ)
      (Matrix.toLin' X.1 ∘ₗ Matrix.toLin' Y.1) = (1 / 2 : ℂ) * (2 * traceBilinForm (Fin l) ℂ X Y)
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, traceBilinForm_apply]; ring

/-- Dynkin index of the adjoint representation: $T_{\mathfrak{su}(l)}(\mathrm{adj}) = l$. -/
theorem hasFormRatio_ad_normalizedTraceForm (l : ℕ) :
    (ad ℂ (sl (Fin l) ℂ)).HasFormRatio
      (normalizedTraceForm l) (BilinForm.endTraceForm ℂ (sl (Fin l) ℂ)) (l : ℂ) := by
  have h := (hasFormRatio_ad_traceBilinForm (Fin l) ℂ).smul_left (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [Fintype.card_fin] at h; rw [normalizedTraceForm_def]
  rwa [show (2 : ℂ)⁻¹ * (2 * (l : ℂ)) = (l : ℂ) by ring] at h

/-- Embedding index $I_{\mathfrak{su}(l_\alpha) \hookrightarrow \mathfrak{su}(N)} = \alpha$ under
`normalizedTraceForm`. -/
theorem hasFormRatio_blockSlEmbeddingInto_normalizedTraceForm (α l N : ℕ) (hαl : α * l ≤ N) :
    (blockSlEmbeddingInto α l N hαl).HasFormRatio
      (normalizedTraceForm l) (normalizedTraceForm N) (α : ℂ) := by
  rw [normalizedTraceForm_def, normalizedTraceForm_def]
  have h := ((hasFormRatio_blockSlEmbeddingInto α l N hαl).smul_right (2 : ℂ)).smul_left
    (two_ne_zero : (2 : ℂ) ≠ 0)
  rwa [show (2 : ℂ)⁻¹ * (2 * (α : ℂ)) = (α : ℂ) by ring] at h

/-- Nambu--Goldstone contribution $k_{\mathfrak{su}(l_\alpha)}^{\mathrm{NG}}$ (`eq:kGBcont`). -/
def kNG {N : ℕ} (Y : Nat.Partition N) (α : ℕ) : ℚ :=
  -4 * ∑ i ∈ Finset.Icc 1 N, ngPairCount α i * (Y.parts.count i : ℚ)
theorem kNG_def {N : ℕ} (Y : Nat.Partition N) (α : ℕ) :
    kNG Y α = -4 * ∑ i ∈ Finset.Icc 1 N, ngPairCount α i * (Y.parts.count i : ℚ) := by rfl

/-- Explicit absolute-value formula for $k_{\mathfrak{su}(l_\alpha)}^{\mathrm{NG}}$
(`eq:kGBcont`). -/
theorem kNG_eq_explicit {N : ℕ} (Y : Nat.Partition N) (α : ℕ) :
    kNG Y α =
      -∑ i ∈ Finset.Icc 1 N,
        ((((α : ℤ) + (i : ℤ) - |(α : ℤ) - (i : ℤ)|) *
          ((α : ℤ) + (i : ℤ) - 2 + |(α : ℤ) - (i : ℤ)|) : ℤ) : ℚ) / 2 *
          (Y.parts.count i : ℚ) := by
  rw [kNG_def, show (-4 : ℚ) = -(4 : ℚ) by norm_num, neg_mul, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [ngPairCount_def]; ring

private theorem sum_map_eq_sum_Icc_count {N : ℕ} (Y : Nat.Partition N) (f : ℕ → ℚ) :
    (Y.parts.map f).sum = ∑ i ∈ Finset.Icc 1 N, f i * (Y.parts.count i : ℚ) := by
  have h1 : ∀ s : Multiset ℕ, (s.map f).sum = ∑ i ∈ s.toFinset, f i * (s.count i : ℚ) := by
    intro s; refine Multiset.induction_on s (by simp) fun a s ih ↦ ?_
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit : ∀ i ∈ s.toFinset, f i * ((Multiset.count i (a ::ₘ s) : ℕ) : ℚ) =
          f i * (s.count i : ℚ) + if i = a then f a else 0 := fun i _ ↦ by
        by_cases h : i = a
        · subst h; rw [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
          simp only [↓reduceIte]; ring
        · rw [Multiset.count_cons_of_ne h]; simp only [h, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' s.toFinset a]
      simp only [ha, ↓reduceIte, add_comm]
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, Nat.cast_one, mul_one]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Multiset.count_cons_of_ne (fun h ↦ ha (by subst h; exact hi))]
  rw [h1 Y.parts]
  exact Finset.sum_subset (toFinset_parts_subset_Icc Y) fun _ _ hi ↦ by
    rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hi), Nat.cast_zero, mul_zero]

/-- Direct sum over the multiset `Y.parts` for `kNG Y α`. -/
theorem kNG_eq_sum_parts {N : ℕ} (Y : Nat.Partition N) (α : ℕ) :
    kNG Y α = -4 * (Y.parts.map (ngPairCount α)).sum := by rw [kNG_def, sum_map_eq_sum_Icc_count]

/-- Representation-theoretic splitting of `kNG` into adjoint (`i = α`, Dynkin index `l_α`) and
fundamental/antifundamental (`i ≠ α`, Dynkin index `l_i / 2 + l_i / 2`) contributions
(`1 ≤ α ≤ N`). -/
theorem kNG_eq_decomp {N : ℕ} (Y : Nat.Partition N) {α : ℕ} (hα₁ : 1 ≤ α) (hα₂ : α ≤ N) :
    kNG Y α =
      -4 * (ngPairCount α α * (Y.parts.count α : ℚ) +
        ∑ i ∈ (Finset.Icc 1 N).erase α,
          ngPairCount α i * ((1 / 2 : ℚ) * (Y.parts.count i : ℚ) +
            (Y.parts.count i : ℚ) * (1 / 2 : ℚ))) := by
  rw [kNG_def, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hα₁, hα₂⟩)]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- When all parts of `Y` are at most `α` (`1 ≤ α`), `kNG Y α = -2 * (α - 1) * N`. -/
theorem kNG_of_le_alpha {N : ℕ} (Y : Nat.Partition N) {α : ℕ} (hα : 1 ≤ α)
    (hle : ∀ i ∈ Y.parts, i ≤ α) : kNG Y α = -2 * ((α : ℚ) - 1) * (N : ℚ) := by
  rw [kNG_eq_sum_parts, show Y.parts.map (ngPairCount α) =
      Y.parts.map fun i : ℕ ↦ (i : ℚ) * (((α : ℚ) - 1) / 2) from
    Multiset.map_congr rfl fun i hi ↦ by
      rw [ngPairCount_eq_min_max hα (Y.parts_pos hi), min_eq_right (hle i hi),
        max_eq_left (hle i hi), Nat.cast_mul, Nat.cast_sub hα, Nat.cast_one]; ring,
    Multiset.sum_map_mul_right, ← Nat.cast_multiset_sum, Y.parts_sum]; ring

/-- IR flavour central charge $k_{\mathfrak{su}(l_\alpha)}^{\mathrm{IR}} =
\alpha\,k_{\mathfrak{su}(N)}^{\mathrm{UV}} + k_{\mathfrak{su}(l_\alpha)}^{\mathrm{NG}}$
(`eq:ksulredpunc`). -/
def flavourCentralChargeIR (p b N : ℕ) (Y : Nat.Partition N) (α : ℕ) : ℚ :=
  (α : ℚ) * flavourCentralChargeUV p b N + kNG Y α
theorem flavourCentralChargeIR_def (p b N : ℕ) (Y : Nat.Partition N) (α : ℕ) :
    flavourCentralChargeIR p b N Y α = (α : ℚ) * flavourCentralChargeUV p b N + kNG Y α := by rfl

/-- For `[1^N]` and `α = 1`, `kNG` vanishes and `flavourCentralChargeIR` recovers UV. -/
@[simp] theorem flavourCentralChargeIR_ones (p b N : ℕ) :
    flavourCentralChargeIR p b N (TauCeti.Nat.Partition.ones N) 1 =
      flavourCentralChargeUV p b N := by
  rw [flavourCentralChargeIR_def, kNG_eq_sum_parts, TauCeti.Nat.Partition.ones_parts]; simp

/-- Vanishing of the IR flavour central charge (`eq:zeroflavcc`): in a Type I theory (`b = N`,
`1 ≤ p`), any factor $\mathfrak{su}(l_p)$ with all parts of `Y` at most `p` has
$k_{\mathfrak{su}(l_p)}^{\mathrm{IR}} = 0$. -/
theorem flavourCentralChargeIR_typeI_eq_zero_of_le {p N : ℕ} (hp : 1 ≤ p) (Y : Nat.Partition N)
    (hle : ∀ i ∈ Y.parts, i ≤ p) : flavourCentralChargeIR p N N Y p = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [flavourCentralChargeIR_def, flavourCentralChargeUV_typeI (by omega) N,
    kNG_of_le_alpha Y hp hle]; field_simp; ring

end ClebschGordanAndDynkin

/-! ### 4. Slodowy Slice and Kleinian Singularity Dimension -/

section SlodowySliceDimension

/-- **Dimension of the transverse intersection of a nilpotent orbit and a Slodowy slice in
$\mathfrak{sl}_N(\mathbb{C})$**: for `1 ≤ N`, an $\mathfrak{sl}_2$-triple `(h, e, f)` with `e`
nilpotent of Jordan type `μ`, and `x ∈ slodowySlice ℂ e f` nilpotent of Jordan type `λ`,
$[\mathfrak{sl}_N, x] \cap \ker(\mathrm{ad}\,f)$ has dimension
$\sum_j (\mu'_j)^2 - \sum_j (\lambda'_j)^2$. -/
theorem finrank_range_ad_inf_ker_ad_f_add_sum_sq_conjugate {N : ℕ} (hN : 1 ≤ N)
    {h e f x : sl (Fin N) ℂ} (t : IsSl2Triple h e f)
    (hx_slice : x ∈ TauCeti.slodowySlice ℂ e f)
    (hx : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)))
    (he : IsNilpotent (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ)))
    {lam mu : Nat.Partition N}
    (hlam : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (x : Matrix (Fin N) (Fin N) ℂ)) hx).parts = lam.parts)
    (hmu : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (e : Matrix (Fin N) (Fin N) ℂ)) he).parts = mu.parts) :
    finrank ℂ ↥(LinearMap.range (ad ℂ (sl (Fin N) ℂ) x) ⊓
        LinearMap.ker (ad ℂ (sl (Fin N) ℂ) f)) +
      (lam.conjugate.parts.map (· ^ 2)).sum = (mu.conjugate.parts.map (· ^ 2)).sum := by
  have hcard : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (by omega)
  have htrans := t.finrank_range_ad_inf_ker_ad_f_add_finrank_ker_ad hx_slice
  have hkx := TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts hcard x hx
  have hke := TauCeti.finrank_ker_ad_sl_add_one_eq_sum_sq_conjugate_parts hcard e he
  rw [sum_sq_conjugate_eq_of_parts_eq hlam] at hkx
  rw [sum_sq_conjugate_eq_of_parts_eq hmu] at hke; omega

/-- The two-row partition `[κ, 2]` of `κ + 2` for `2 ≤ κ`. -/
def twoRowPartition (κ : ℕ) (hκ : 2 ≤ κ) : Nat.Partition (κ + 2) where
  parts := {κ, 2}
  parts_pos := fun hi ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi; omega
  parts_sum := by simp
@[simp] theorem twoRowPartition_parts (κ : ℕ) (hκ : 2 ≤ κ) :
    (twoRowPartition κ hκ).parts = {κ, 2} := by rfl

/-- Conjugate column-square sum for `[κ + 1, 1]`: $\sum_j (\lambda'_j)^2 = \kappa + 4$. -/
theorem sum_sq_conjugate_singletonSecondRow (κ : ℕ) :
    ((TauCeti.Nat.Partition.singletonSecondRow κ).conjugate.parts.map (· ^ 2)).sum = κ + 4 := by
  have h := (Nat.Partition.sum_sq_conjugate_parts_eq_add_two_iff
    (TauCeti.Nat.Partition.singletonSecondRow κ)).mpr (by
      rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; simp)
  omega

/-- Conjugate column-square sum for `[κ, 2]` (`2 ≤ κ`): $\sum_j (\mu'_j)^2 = \kappa + 6$. -/
theorem sum_sq_conjugate_twoRowPartition (κ : ℕ) (hκ : 2 ≤ κ) :
    ((twoRowPartition κ hκ).conjugate.parts.map (· ^ 2)).sum = κ + 6 := by
  rw [Nat.Partition.sum_sq_conjugate_parts_eq_add_two_mul_sum_choose_two,
    show Finset.range (κ + 2) = {0, 1} ∪ (Finset.range (κ + 2) \ {0, 1}) by
      ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_range]; omega,
    Finset.sum_union Finset.disjoint_sdiff]
  have h01 : ∑ k ∈ ({0, 1} : Finset ℕ),
      ((twoRowPartition κ hκ).parts.filter (k < ·)).card.choose 2 = 2 := by
    rw [Finset.sum_pair zero_ne_one, twoRowPartition_parts]
    have hf : ∀ m ≤ 1, ({κ, 2} : Multiset ℕ).filter (m < ·) = {κ, 2} := fun m hm ↦
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx; omega
    rw [hf 0 (by omega), hf 1 le_rfl]; norm_num
  have hrest : ∑ k ∈ Finset.range (κ + 2) \ {0, 1},
      ((twoRowPartition κ hκ).parts.filter (k < ·)).card.choose 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hk
      apply Nat.choose_eq_zero_of_lt
      rw [twoRowPartition_parts, Multiset.insert_eq_cons, Multiset.filter_cons,
        Multiset.filter_singleton]
      split_ifs <;> first | omega | simp
  rw [h01, hrest, add_zero]

/-- **Kleinian singularity intersection dimension** (Section 3.3.3): for `2 ≤ κ`, every point `x`
in $\mathbb{O}_{[\kappa+1,1]} \cap \mathcal{S}_{\mathfrak{f}_{[\kappa,2]}}$ inside
$\mathfrak{sl}_{\kappa+2}(\mathbb{C})$ has transverse tangent space of complex dimension `2`
(quaternionic dimension `1`, matching $\mathbb{C}^2 / \mathbb{Z}_\kappa$). -/
theorem finrank_kleinian_slodowy_slice {κ : ℕ} (hκ : 2 ≤ κ)
    {h e f x : sl (Fin (κ + 2)) ℂ} (t : IsSl2Triple h e f)
    (hx_slice : x ∈ TauCeti.slodowySlice ℂ e f)
    (hx : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin (κ + 2)) (Fin (κ + 2)) ℂ)))
    (he : IsNilpotent (Matrix.toLinAlgEquiv' (e : Matrix (Fin (κ + 2)) (Fin (κ + 2)) ℂ)))
    (hlam : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (x : Matrix (Fin (κ + 2)) (Fin (κ + 2)) ℂ)) hx).parts =
      (TauCeti.Nat.Partition.singletonSecondRow κ).parts)
    (hmu : (Module.End.jordanPartition
      (Matrix.toLinAlgEquiv' (e : Matrix (Fin (κ + 2)) (Fin (κ + 2)) ℂ)) he).parts =
      (twoRowPartition κ hκ).parts) :
    finrank ℂ ↥(LinearMap.range (ad ℂ (sl (Fin (κ + 2)) ℂ) x) ⊓
        LinearMap.ker (ad ℂ (sl (Fin (κ + 2)) ℂ) f)) = 2 := by
  have hdim := finrank_range_ad_inf_ker_ad_f_add_sum_sq_conjugate (by omega) t hx_slice hx he
    hlam hmu
  rw [sum_sq_conjugate_singletonSecondRow, sum_sq_conjugate_twoRowPartition] at hdim; omega

private theorem single_mul_single_fin4 (i j k l : Fin 4) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := by
  by_cases h : j = k <;> simp [h]

private theorem finrank_ker_eq_of_equiv {m : ℕ} {g : Module.End ℂ (Fin 4 → ℂ)}
    (toF : (Fin 4 → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (invF : (Fin m → ℂ) → (Fin 4 → ℂ))
    (hker : ∀ w, g (invF w) = 0) (hl : ∀ v, g v = 0 → invF (toF v) = v)
    (hr : ∀ w, toF (invF w) = w) : finrank ℂ (LinearMap.ker g) = m := by
  let eqv : LinearMap.ker g ≃ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun v ↦ toF v.1, map_add' := fun _ _ ↦ map_add toF _ _,
      map_smul' := fun c _ ↦ map_smul toF c _, invFun := fun w ↦ ⟨invF w, hker w⟩,
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (hl v hv), right_inv := hr }
  rw [eqv.finrank_eq, Module.finrank_fin_fun]

private theorem sl4_witness_e_x_kernels :
    let eM : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 1 1 + Matrix.single 2 3 1
    let xM : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.single 0 1 1 + Matrix.single 2 3 1 + Matrix.single 0 2 1 + Matrix.single 1 3 1
    (Matrix.toLinAlgEquiv' eM) ^ 2 = 0 ∧
      finrank ℂ (LinearMap.ker ((Matrix.toLinAlgEquiv' eM) ^ 1)) = 2 ∧
      (Matrix.toLinAlgEquiv' xM) ^ 3 = 0 ∧
      finrank ℂ (LinearMap.ker ((Matrix.toLinAlgEquiv' xM) ^ 1)) = 2 ∧
      finrank ℂ (LinearMap.ker ((Matrix.toLinAlgEquiv' xM) ^ 2)) = 3 := by
  intro eM xM
  have he2M : eM * eM = 0 := by simp [eM, add_mul, mul_add]
  have hx2M : xM * xM = Matrix.single 0 3 2 := by
    rw [show xM * xM = Matrix.single 0 3 1 + Matrix.single 0 3 1 by simp [xM, add_mul, mul_add],
      ← Matrix.single_add]; norm_num
  have hx3M : xM * xM * xM = 0 := by rw [hx2M]; simp [xM, mul_add]
  refine ⟨by rw [sq, ← map_mul, he2M, map_zero], ?_,
    by rw [pow_succ, sq, ← map_mul, ← map_mul, hx3M, map_zero], ?_, ?_⟩
  · rw [pow_one]
    refine finrank_ker_eq_of_equiv
      ⟨⟨fun v i ↦ if i = 0 then v 0 else v 2, fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> simp⟩ (fun w ↦ ![w 0, 0, w 1, 0])
      (fun w ↦ by ext i; fin_cases i <;>
        simp [eM, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Matrix.single_apply])
      (fun v hv ↦ by
        have h0 := congrFun hv 0; have h2 := congrFun hv 2
        simp [eM, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
          Matrix.single_apply] at h0 h2
        ext i; fin_cases i <;> simp [h0, h2])
      (fun _ ↦ by ext i; fin_cases i <;> simp)
  · rw [pow_one]
    refine finrank_ker_eq_of_equiv
      ⟨⟨fun v i ↦ if i = 0 then v 0 else v 1, fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> simp⟩ (fun w ↦ ![w 0, w 1, -w 1, 0])
      (fun w ↦ by ext i; fin_cases i <;>
        simp [xM, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Matrix.single_apply])
      (fun v hv ↦ by
        have h0 := congrFun hv 0; have h1 := congrFun hv 1
        simp [xM, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
          Matrix.single_apply] at h0 h1
        ext i; fin_cases i <;> simp [h1, eq_neg_of_add_eq_zero_right h0])
      (fun _ ↦ by ext i; fin_cases i <;> simp)
  · refine finrank_ker_eq_of_equiv
      ⟨⟨fun v i ↦ v ⟨i.1, by omega⟩, fun _ _ ↦ by ext i; simp⟩, fun _ _ ↦ by ext i; simp⟩
      (fun w ↦ ![w 0, w 1, w 2, 0])
      (fun w ↦ by rw [sq, ← map_mul, hx2M]; ext i; fin_cases i <;>
        simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Matrix.single_apply])
      (fun v hv ↦ by
        rw [sq, ← map_mul, hx2M] at hv; have h0 := congrFun hv 0
        simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Matrix.single_apply] at h0
        ext i; fin_cases i <;> simp [h0])
      (fun _ ↦ by ext i; fin_cases i <;> simp)

/-- **Intended-domain non-vacuity witness** for `finrank_kleinian_slodowy_slice` at `κ = 2`
($\mathfrak{sl}_4(\mathbb{C})$): there exist an explicit $\mathfrak{sl}_2$-triple `(h, e, f)`
with `e` of Jordan type `[2, 2]` and a nilpotent `x ∈ slodowySlice ℂ e f` of Jordan type `[3, 1]`
whose transverse tangent space has complex dimension `2`. -/
theorem kleinian_sl4_witness :
    ∃ (h e f x : sl (Fin 4) ℂ)
      (hx : IsNilpotent (Matrix.toLinAlgEquiv' (x : Matrix (Fin 4) (Fin 4) ℂ)))
      (he : IsNilpotent (Matrix.toLinAlgEquiv' (e : Matrix (Fin 4) (Fin 4) ℂ))),
      IsSl2Triple h e f ∧ x ∈ TauCeti.slodowySlice ℂ e f ∧
      (Module.End.jordanPartition
        (Matrix.toLinAlgEquiv' (x : Matrix (Fin 4) (Fin 4) ℂ)) hx).parts =
        (TauCeti.Nat.Partition.singletonSecondRow 2).parts ∧
      (Module.End.jordanPartition
        (Matrix.toLinAlgEquiv' (e : Matrix (Fin 4) (Fin 4) ℂ)) he).parts =
        (twoRowPartition 2 le_rfl).parts ∧
      finrank ℂ ↥(LinearMap.range (ad ℂ (sl (Fin 4) ℂ) x) ⊓
        LinearMap.ker (ad ℂ (sl (Fin 4) ℂ) f)) = 2 := by
  let h : sl (Fin 4) ℂ := singleSubSingle 0 1 1 + singleSubSingle 2 3 1
  let e : sl (Fin 4) ℂ := single 0 1 (by decide) 1 + single 2 3 (by decide) 1
  let f : sl (Fin 4) ℂ := single 1 0 (by decide) 1 + single 3 2 (by decide) 1
  let x : sl (Fin 4) ℂ := e + single 0 2 (by decide) 1 + single 1 3 (by decide) 1
  have hh : (h : Matrix (Fin 4) (Fin 4) ℂ) = (Matrix.single 0 0 1 - Matrix.single 1 1 1) +
      (Matrix.single 2 2 1 - Matrix.single 3 3 1) := by simp [h, val_singleSubSingle]
  have hev : (e : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.single 0 1 1 + Matrix.single 2 3 1 := by
    simp [e, val_single]
  have hfv : (f : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.single 1 0 1 + Matrix.single 3 2 1 := by
    simp [f, val_single]
  have hxv : (x : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.single 0 1 1 + Matrix.single 2 3 1 +
      Matrix.single 0 2 1 + Matrix.single 1 3 1 := by simp [x, e, val_single]
  have ht : IsSl2Triple h e f := by
    refine ⟨fun h0 ↦ ?_, ?_, ?_, ?_⟩
    · have h00 := congrArg (fun M : sl (Fin 4) ℂ ↦ (M : Matrix (Fin 4) (Fin 4) ℂ) 0 0) h0
      simp [hh] at h00
    · apply Subtype.ext; change e.1 * f.1 - f.1 * e.1 = h.1; rw [hev, hfv, hh]
      simp only [add_mul, mul_add, single_mul_single_fin4, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      abel
    · rw [two_nsmul]; apply Subtype.ext; change h.1 * e.1 - e.1 * h.1 = e.1 + e.1; rw [hh, hev]
      simp only [add_mul, mul_add, sub_mul, mul_sub, single_mul_single_fin4, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]; abel
    · rw [two_nsmul]; apply Subtype.ext; change h.1 * f.1 - f.1 * h.1 = -(f.1 + f.1); rw [hh, hfv]
      simp only [add_mul, mul_add, sub_mul, mul_sub, single_mul_single_fin4, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]; abel
  have hx_slice : x ∈ TauCeti.slodowySlice ℂ e f := by
    rw [TauCeti.mem_slodowySlice]; apply Subtype.ext
    change f.1 * (x.1 - e.1) - (x.1 - e.1) * f.1 = 0
    rw [show x.1 - e.1 = Matrix.single 0 2 1 + Matrix.single 1 3 1 by rw [hxv, hev]; abel, hfv]
    simp [add_mul, mul_add]
  obtain ⟨he2, he1, hx3, hx1, hx2⟩ := sl4_witness_e_x_kernels
  let ge := Matrix.toLinAlgEquiv' (e : Matrix (Fin 4) (Fin 4) ℂ)
  let gx := Matrix.toLinAlgEquiv' (x : Matrix (Fin 4) (Fin 4) ℂ)
  have he_nil : IsNilpotent ge := ⟨2, by dsimp only [ge]; rw [hev]; exact he2⟩
  have hx_nil : IsNilpotent gx := ⟨3, by dsimp only [gx]; rw [hxv]; exact hx3⟩
  have hker0 : ∀ g : Module.End ℂ (Fin 4 → ℂ), finrank ℂ (LinearMap.ker (g ^ 0)) = 0 :=
    fun g ↦ by rw [pow_zero]; exact finrank_bot ℂ (Fin 4 → ℂ)
  have hkerTop : ∀ (g : Module.End ℂ (Fin 4 → ℂ)) {m n : ℕ}, g ^ m = 0 → m ≤ n →
      finrank ℂ (LinearMap.ker (g ^ n)) = 4 := fun g m n hm hmn ↦ by
    rw [show g ^ n = 0 by rw [← Nat.add_sub_of_le hmn, pow_add, hm, zero_mul],
      LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  have hmu : (Module.End.jordanPartition ge he_nil).parts = (twoRowPartition 2 le_rfl).parts := by
    apply Nat.Partition.parts_eq_of_count_succ; intro k
    rw [Module.End.count_jordanPartition_parts_succ, twoRowPartition_parts]
    have h1 : finrank ℂ (LinearMap.ker (ge ^ 1)) = 2 :=
      (congrArg (fun M ↦ finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' M ^ 1))) hev).trans he1
    have h2 : ∀ n, 2 ≤ n → finrank ℂ (LinearMap.ker (ge ^ n)) = 4 :=
      fun n hn ↦ hkerTop ge (by dsimp only [ge]; rw [hev]; exact he2) hn
    match k with
    | 0 => rw [hker0, h1, h2 2 le_rfl]; decide
    | 1 => rw [h1, h2 2 le_rfl, h2 3 (by omega)]; decide
    | k + 2 => rw [h2 (k + 2) (by omega), h2 (k + 3) (by omega), h2 (k + 4) (by omega)]; simp
  have hlam : (Module.End.jordanPartition gx hx_nil).parts =
      (TauCeti.Nat.Partition.singletonSecondRow 2).parts := by
    apply Nat.Partition.parts_eq_of_count_succ; intro k
    rw [Module.End.count_jordanPartition_parts_succ, TauCeti.Nat.Partition.singletonSecondRow_parts]
    have h1 : finrank ℂ (LinearMap.ker (gx ^ 1)) = 2 :=
      (congrArg (fun M ↦ finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' M ^ 1))) hxv).trans hx1
    have h2 : finrank ℂ (LinearMap.ker (gx ^ 2)) = 3 :=
      (congrArg (fun M ↦ finrank ℂ (LinearMap.ker (Matrix.toLinAlgEquiv' M ^ 2))) hxv).trans hx2
    have h3 : ∀ n, 3 ≤ n → finrank ℂ (LinearMap.ker (gx ^ n)) = 4 :=
      fun n hn ↦ hkerTop gx (by dsimp only [gx]; rw [hxv]; exact hx3) hn
    match k with
    | 0 => rw [hker0, h1, h2]; decide
    | 1 => rw [h1, h2, h3 3 le_rfl]; decide
    | 2 => rw [h2, h3 3 le_rfl, h3 4 (by omega)]; decide
    | k + 3 => rw [h3 (k + 3) (by omega), h3 (k + 4) (by omega), h3 (k + 5) (by omega)]
               simp [show k + 4 ≠ 3 by omega]
  exact ⟨h, e, f, x, hx_nil, he_nil, ht, hx_slice, hlam, hmu,
    finrank_kleinian_slodowy_slice le_rfl ht hx_slice hx_nil he_nil hlam hmu⟩

end SlodowySliceDimension

/-! ### 5. Section 4.4 Free Hypermultiplets ($H_{\mathrm{free}}$) and Statement Discrepancies -/

section FreeHypermultipletsAndNotes

/-- Number of extra decoupled free hypermultiplets
$H_{\mathrm{free}} = (N - b) \sum_{i > p - 1} (i - p + 1) l_i$ (`eq:GentypeIisofree`). -/
def hFreeFormula (p b N : ℕ) (Y : Nat.Partition N) : ℕ :=
  (N - b) * (Y.parts.map fun i ↦ i - (p - 1)).sum
theorem hFreeFormula_def (p b N : ℕ) (Y : Nat.Partition N) :
    hFreeFormula p b N Y = (N - b) * (Y.parts.map fun i ↦ i - (p - 1)).sum := by rfl

/-- Filtered-sum form of `hFreeFormula`: `(N - b) * ∑_{i > p - 1} (i - p + 1) * l_i` (`1 ≤ p`). -/
theorem hFreeFormula_eq_sum_filter {p : ℕ} (hp : 1 ≤ p) (b N : ℕ) (Y : Nat.Partition N) :
    (hFreeFormula p b N Y : ℚ) =
      ((N - b : ℕ) : ℚ) *
        ∑ i ∈ (Finset.Icc 1 N).filter (p - 1 < ·),
          ((i : ℚ) - (p : ℚ) + 1) * (Y.parts.count i : ℚ) := by
  rw [hFreeFormula_def, Nat.cast_mul]; congr 1
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  change (Y.parts.map fun i : ℕ ↦ ((i - (p - 1) : ℕ) : ℚ)).sum = _
  rw [sum_map_eq_sum_Icc_count, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [Nat.cast_sub (by omega), Nat.cast_sub hp, Nat.cast_one]; ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_mul]

@[simp] theorem hFreeFormula_ones {p : ℕ} (hp : 2 ≤ p) (b N : ℕ) :
    hFreeFormula p b N (TauCeti.Nat.Partition.ones N) = 0 := by
  rw [hFreeFormula_def, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
    show 1 - (p - 1) = 0 by omega]; simp

/-- Type I theories (`b = N`) carry zero extra free hypermultiplets. -/
theorem hFreeFormula_typeI (p N : ℕ) (Y : Nat.Partition N) :
    hFreeFormula p N N Y = 0 := by simp [hFreeFormula_def]

/-- When every part of `Y` is at most `p - 1`, `hFreeFormula p b N Y = 0`. -/
theorem hFreeFormula_of_le (p b N : ℕ) (Y : Nat.Partition N)
    (hle : ∀ i ∈ Y.parts, i ≤ p - 1) : hFreeFormula p b N Y = 0 := by
  rw [hFreeFormula_def, Multiset.sum_eq_zero_iff.mpr fun _ hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩; exact Nat.sub_eq_zero_of_le (hle i hi),
    mul_zero]

/-- Partition `Y_R1 = [(p - 1)^{N - b}, Y]` of `(N - b) * p + b` (`fig:VariousHiggs`). -/
def higgsPartitionR1 (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N) (Y : Nat.Partition N) :
    Nat.Partition ((N - b) * p + b) where
  parts := Multiset.replicate (N - b) (p - 1) + Y.parts
  parts_pos := fun hi ↦ by
    rcases Multiset.mem_add.mp hi with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; omega
    · exact Y.parts_pos h
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Y.parts_sum]
    conv_rhs => rw [show p = (p - 1) + 1 by omega]
    rw [Nat.mul_add, mul_one, Nat.add_assoc, Nat.sub_add_cancel hbN]
@[simp] theorem higgsPartitionR1_parts (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N)
    (Y : Nat.Partition N) :
    (higgsPartitionR1 p b N hp hbN Y).parts = Multiset.replicate (N - b) (p - 1) + Y.parts := by rfl

/-- Partition `Y_R2 = [(p - 1)^{N - b}, 1^N]` of `(N - b) * p + b` (`fig:VariousHiggs`). -/
def higgsPartitionR2 (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N) : Nat.Partition ((N - b) * p + b) :=
  higgsPartitionR1 p b N hp hbN (TauCeti.Nat.Partition.ones N)
@[simp] theorem higgsPartitionR2_parts (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N) :
    (higgsPartitionR2 p b N hp hbN).parts =
      Multiset.replicate (N - b) (p - 1) + Multiset.replicate N 1 := by
  rw [higgsPartitionR2, higgsPartitionR1_parts, TauCeti.Nat.Partition.ones_parts]

private theorem sum_min_add_sum_sub_multiset (s : Multiset ℕ) (r : ℕ) :
    (s.map (min r)).sum + (s.map fun i ↦ i - r).sum = s.sum := by
  refine Multiset.induction_on s (by simp) fun a s ih ↦ ?_
  simp only [Multiset.map_cons, Multiset.sum_cons]; omega

private theorem two_mul_ngCount_add_sum_filter_sq {N : ℕ} (Y : Nat.Partition N) {B : ℕ}
    (hB : ∀ i ∈ Y.parts, i ≤ B) :
    (2 * ngCount Y : ℤ) + ∑ k ∈ Finset.range B, ((Y.parts.filter (k < ·)).card : ℤ) ^ 2 =
      (N : ℤ) ^ 2 := by
  have hs := Y.sum_map_conjugate_parts (· ^ 2) (by norm_num) hB
  exact_mod_cast (hs ▸ two_mul_ngCount_add_sum_sq_conjugate_parts Y)

/-- **Conjugate-partition derivation of $H_{\mathrm{free}}$**: the net difference of
Nambu--Goldstone modes along `fig:VariousHiggs`, `ngCount Y_R1 - ngCount Y_R2 - ngCount Y`,
equals `hFreeFormula p b N Y`. -/
theorem hFree_eq_ngCount_diff (p b N : ℕ) (hp : 2 ≤ p) (hbN : b ≤ N) (Y : Nat.Partition N) :
    (ngCount (higgsPartitionR1 p b N hp hbN Y) : ℤ) -
      (ngCount (higgsPartitionR2 p b N hp hbN) : ℤ) - (ngCount Y : ℤ) =
      (hFreeFormula p b N Y : ℤ) := by
  set B := max N (p - 1); have hr : 0 < p - 1 := by omega
  have h1z := two_mul_ngCount_add_sum_filter_sq (higgsPartitionR1 p b N hp hbN Y) (B := B)
    fun i hi ↦ by
      rcases Multiset.mem_add.mp (higgsPartitionR1_parts p b N hp hbN Y ▸ hi) with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; exact le_max_right _ _
      · exact (Nat.Partition.le_of_mem_parts h).trans (le_max_left _ _)
  have h2z := two_mul_ngCount_add_sum_filter_sq (higgsPartitionR2 p b N hp hbN) (B := B)
    fun i hi ↦ by
      rcases Multiset.mem_add.mp (higgsPartitionR2_parts p b N hp hbN ▸ hi) with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; exact le_max_right _ _
      · rw [(Multiset.mem_replicate.mp h).2]; exact (by omega : 1 ≤ p - 1).trans (le_max_right _ _)
  have hLz := two_mul_ngCount_add_sum_filter_sq Y (B := B) fun i hi ↦
    (Nat.Partition.le_of_mem_parts hi).trans (le_max_left _ _)
  have hflt_rep : ∀ (m v k : ℕ),
      ((Multiset.replicate m v).filter (k < ·)).card = if k < v then m else 0 := fun m v k ↦ by
    split_ifs with hk
    · rw [Multiset.filter_eq_self.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact hk,
        Multiset.card_replicate]
    · rw [Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact hk,
        Multiset.card_zero]
  have hdiff_sum :
      (∑ k ∈ Finset.range B,
          (((higgsPartitionR2 p b N hp hbN).parts.filter (k < ·)).card : ℤ) ^ 2) -
        (∑ k ∈ Finset.range B,
          (((higgsPartitionR1 p b N hp hbN Y).parts.filter (k < ·)).card : ℤ) ^ 2) +
        (∑ k ∈ Finset.range B, ((Y.parts.filter (k < ·)).card : ℤ) ^ 2) =
        (N : ℤ) ^ 2 + 2 * ((N - b : ℕ) : ℤ) * ((N : ℤ) - (boxesUpToCol Y (p - 1) : ℤ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.range B,
        ((((higgsPartitionR2 p b N hp hbN).parts.filter (k < ·)).card : ℤ) ^ 2 -
          (((higgsPartitionR1 p b N hp hbN Y).parts.filter (k < ·)).card : ℤ) ^ 2 +
          ((Y.parts.filter (k < ·)).card : ℤ) ^ 2) =
          (if k = 0 then (N : ℤ) ^ 2 + 2 * ((N - b : ℕ) : ℤ) * (N : ℤ) else 0) -
            (if k < p - 1 then 2 * ((N - b : ℕ) : ℤ) * ((Y.parts.filter (k < ·)).card : ℤ)
              else 0) := fun k _ ↦ by
      rw [higgsPartitionR1_parts, higgsPartitionR2_parts, Multiset.filter_add, Multiset.filter_add,
        Multiset.card_add, Multiset.card_add]; simp_rw [hflt_rep]
      by_cases hk0 : k = 0
      · subst hk0; simp only [hr, Nat.one_pos, ↓reduceIte, Nat.cast_add]; ring
      · have hk1 : ¬ k < 1 := by omega
        by_cases hkr : k < p - 1
        · simp only [hk0, hk1, hkr, ↓reduceIte, add_zero, Nat.cast_add]; ring
        · simp only [hk0, hk1, hkr, ↓reduceIte, zero_add, add_zero, Nat.cast_zero]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range B) 0,
      ← Finset.sum_filter,
      show (Finset.range B).filter (· < p - 1) = Finset.range (p - 1) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← Finset.mul_sum, boxesUpToCol_eq_sum_range_filter]
    have h0B : 0 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
    simp only [h0B, ↓reduceIte]; push_cast; ring
  have hboxes : boxesUpToCol Y (p - 1) + (Y.parts.map fun i ↦ i - (p - 1)).sum = N := by
    rw [boxesUpToCol_def]; simpa only [Y.parts_sum] using sum_min_add_sum_sub_multiset Y.parts _
  have hfreez : (hFreeFormula p b N Y : ℤ) =
      ((N - b : ℕ) : ℤ) * ((N : ℤ) - (boxesUpToCol Y (p - 1) : ℤ)) := by
    rw [hFreeFormula_def, Nat.cast_mul,
      show ((Y.parts.map fun i ↦ i - (p - 1)).sum : ℤ) =
        (N : ℤ) - (boxesUpToCol Y (p - 1) : ℤ) by omega]
  linarith

/-- Exact identity for $n_{p-1,i}$ from `eq:GBinL` / `eq:GBinR1` (`1 ≤ p`):
$n_{p-1,i} = (2pi - p - 3i + 1 + |i - p + 1|) / 4$. -/
theorem ngPairCount_pred_eq {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    ngPairCount (p - 1) i = ((2 * (p : ℤ) * (i : ℤ) - (p : ℤ) - 3 * (i : ℤ) + 1 +
      |(i : ℤ) - (p : ℤ) + 1| : ℤ) : ℚ) / 4 := by
  rw [ngPairCount_def, Nat.cast_sub hp, Nat.cast_one,
    show |((p : ℤ) - 1) - (i : ℤ)| = |(i : ℤ) - (p : ℤ) + 1| by rw [← abs_neg]; congr 1; ring]
  rcases le_total ((p : ℤ) - 1) (i : ℤ) with h | h
  · rw [abs_of_nonneg (by omega)]; push_cast; ring
  · rw [abs_of_nonpos (by omega)]; push_cast; ring

/-- **Representation-theoretic derivation of $H_{\mathrm{free}}$** (Section 4.4, L3107--L3118):
the net Nambu--Goldstone count from the adjoint branching rules equals `hFreeFormula p b N Y`. -/
theorem hFreeFormula_eq_ngPairCount_diff {p : ℕ} (hp : 2 ≤ p) (b N : ℕ) (Y : Nat.Partition N) :
    2 * ((N - b : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 N, ngPairCount (p - 1) i * (Y.parts.count i : ℚ)) -
      2 * ((N - b : ℕ) : ℚ) * (N : ℚ) * ngPairCount (p - 1) 1 = (hFreeFormula p b N Y : ℚ) := by
  have h1 : ngPairCount (p - 1) 1 = ((p : ℚ) - 2) / 2 := by
    rw [ngPairCount_one_right (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  have hN : (N : ℚ) = ∑ i ∈ Finset.Icc 1 N, (i : ℚ) * (Y.parts.count i : ℚ) := by
    rw [← sum_map_eq_sum_Icc_count Y (Nat.cast (R := ℚ)), ← Nat.cast_multiset_sum, Y.parts_sum]
  have h2 : ∑ i ∈ Finset.Icc 1 N,
      (2 * ngPairCount (p - 1) i - ((p : ℚ) - 2) * (i : ℚ)) * (Y.parts.count i : ℚ) =
      2 * (∑ i ∈ Finset.Icc 1 N, ngPairCount (p - 1) i * (Y.parts.count i : ℚ)) -
        ((p : ℚ) - 2) * (N : ℚ) := by
    rw [hN, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, hFreeFormula_eq_sum_filter (by omega) b N Y,
    show 2 * ((N - b : ℕ) : ℚ) *
        (∑ i ∈ Finset.Icc 1 N, ngPairCount (p - 1) i * (Y.parts.count i : ℚ)) -
        2 * ((N - b : ℕ) : ℚ) * (N : ℚ) * (((p : ℚ) - 2) / 2) =
      ((N - b : ℕ) : ℚ) * (∑ i ∈ Finset.Icc 1 N,
        (2 * ngPairCount (p - 1) i - ((p : ℚ) - 2) * (i : ℚ)) * (Y.parts.count i : ℚ)) by
      rw [h2]; ring, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [ngPairCount_eq_min_max (by omega : 1 ≤ p - 1) hi1]
  split_ifs with hlt
  · rw [min_eq_left (by omega : p - 1 ≤ i), max_eq_right (by omega : p - 1 ≤ i),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub hi1, Nat.cast_one]; ring
  · rw [min_eq_right (by omega : i ≤ p - 1), max_eq_left (by omega : i ≤ p - 1),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one]; ring

/-- **Statement discrepancy at L3108 (`arXiv:2311.12123v2`)**: on $(p, b, N, [Y]) = (3, 1, 3, [3])$
(with $p - 1 = 2 < 3 = N$), omitting $+|i - p + 1|$ from the numerator of $n_{p-1,i}$ in the L3108
sum yields `1`, whereas `hFreeFormula` and `ngCount Y_R1 - ngCount Y_R2 - ngCount Y` equal `2`. -/
theorem erratum_L3108_missing_abs_counterexample :
    let Y := Nat.Partition.indiscrete 3
    let literalL3108 : ℚ :=
      (∑ i ∈ Finset.Icc (1 : ℕ) 3,
        ((2 * 3 * (i : ℚ) - 3 * (i : ℚ) - 3 + 1) / 4) *
          (2 * (3 - 1 : ℚ) * (Y.parts.count i : ℚ))) -
        ((3 - 2 : ℚ) / 2) * (2 * (3 - 1 : ℚ) * 3)
    literalL3108 = 1 ∧ (hFreeFormula 3 1 3 Y : ℚ) = 2 ∧
      ((ngCount (higgsPartitionR1 3 1 3 (by decide) (by decide) Y) : ℤ) -
        (ngCount (higgsPartitionR2 3 1 3 (by decide) (by decide)) : ℤ) - (ngCount Y : ℤ)) = 2 ∧
      literalL3108 ≠ (hFreeFormula 3 1 3 Y : ℚ) := by
  intro Y literalL3108
  have hY : Y.parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have hlit : literalL3108 = 1 := by
    dsimp only [literalL3108]; rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hY,
      Multiset.count_singleton]; norm_num
  have hfree : (hFreeFormula 3 1 3 Y : ℚ) = 2 := by rw [hFreeFormula_def, hY]; norm_num
  have hdiff : ((ngCount (higgsPartitionR1 3 1 3 (by decide) (by decide) Y) : ℤ) -
      (ngCount (higgsPartitionR2 3 1 3 (by decide) (by decide)) : ℤ) - (ngCount Y : ℤ)) = 2 := by
    rw [hFree_eq_ngCount_diff]; exact_mod_cast hfree
  exact ⟨hlit, hfree, hdiff, by rw [hlit, hfree]; norm_num⟩

/-- **Repaired Type II empty-puncture hypersurface scaling**: for `1 < N` and `N - 1 < p`,
`typeIIEmptyBWeights N p` ($W = t w + x^N + x z^{p - (N - 1)}$) reproduces `scalingX p (N - 1)`
and `scalingZ p (N - 1)`. -/
theorem typeIIEmptyBWeights_scaling_eq {N p : ℕ} (hN : 1 < N) (hbp : N - 1 < p) :
    let q := typeIIEmptyBWeights N p
    let ω3 := q.threeFormWeightC4 1
    q.x / ω3 = scalingX p (N - 1) ∧ q.z / ω3 = scalingZ p (N - 1) := by
  intro q ω3
  obtain ⟨_, hqx, hqz, _⟩ := typeIIEmptyBWeights_scaling hN hbp
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := Nat.cast_sub (by omega)
  rw [hqx, hqz, scalingX_def, scalingZ_def, hN1]; exact ⟨rfl, rfl⟩

/-- **Statement discrepancy at `eq:hypersurfN` (L264, `arXiv:2311.12123v2`)**: on the genuine
Type II theory $D_4^2(\mathfrak{sl}_3, [3])$ (`p = 4, N = 3, b = 2`), `typeIIEmptyWeights 3 4`
gives $\Delta[z] = 2/3 \ne 1/2 = \mathrm{scalingZ}\,4\,2$, while `typeIIEmptyBWeights 3 4`
reproduces $\Delta[z] = 1/2$ and $\Delta[x] = 1/2$. -/
theorem erratum_L264_typeII_hypersurface_counterexample :
    let qLit := typeIIEmptyWeights 3 4
    let qRep := typeIIEmptyBWeights 3 4
    qLit.z / qLit.threeFormWeightC4 1 = 2 / 3 ∧ scalingZ 4 2 = 1 / 2 ∧
      qLit.z / qLit.threeFormWeightC4 1 ≠ scalingZ 4 2 ∧
      qRep.z / qRep.threeFormWeightC4 1 = scalingZ 4 2 ∧
      qRep.x / qRep.threeFormWeightC4 1 = scalingX 4 2 := by
  intro qLit qRep
  obtain ⟨_, _, hqzLit⟩ := typeIIEmptyWeights_scaling (N := 3) (p := 4) (by decide) (by decide)
  obtain ⟨hqxRep, hqzRep⟩ :=
    typeIIEmptyBWeights_scaling_eq (N := 3) (p := 4) (by decide) (by decide)
  have hlit : qLit.z / qLit.threeFormWeightC4 1 = 2 / 3 := by rw [hqzLit]; norm_num
  have hsc : scalingZ 4 2 = 1 / 2 := by rw [scalingZ_def]; norm_num
  exact ⟨hlit, hsc, by rw [hlit, hsc]; norm_num, hqzRep, hqxRep⟩

end FreeHypermultipletsAndNotes

/-! ### 6. Benchmarks on Examples 1--6 and L440 Counterexample -/

section Benchmarks

private def mkPart (N : ℕ) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = N) :
    Nat.Partition N where
  parts := (L : Multiset ℕ)
  parts_pos := fun hx ↦ hpos _ (Multiset.mem_coe.mp hx)
  parts_sum := by simpa using hsum

/-- Partition `[3, 1]` of `4` (Example 2). -/
def part3_1 : Nat.Partition 4 := mkPart 4 [3, 1] (by decide) (by decide)
theorem part3_1_parts : part3_1.parts = ([3, 1] : List ℕ) := by rfl

/-- Partition `[5, 1]` of `6` (Example 3). -/
def part5_1 : Nat.Partition 6 := mkPart 6 [5, 1] (by decide) (by decide)
theorem part5_1_parts : part5_1.parts = ([5, 1] : List ℕ) := by rfl

/-- Partition `[2, 1^2]` of `4` (Example 4). -/
def part2_1_2 : Nat.Partition 4 := mkPart 4 [2, 1, 1] (by decide) (by decide)
theorem part2_1_2_parts : part2_1_2.parts = ([2, 1, 1] : List ℕ) := by rfl

/-- Partition `[2, 1^5]` of `7` (Example 5). -/
def part2_1_5 : Nat.Partition 7 := mkPart 7 [2, 1, 1, 1, 1, 1] (by decide) (by decide)
theorem part2_1_5_parts : part2_1_5.parts = ([2, 1, 1, 1, 1, 1] : List ℕ) := by rfl

/-- Partition `[3^2, 1^4]` of `10` (Example 6). -/
def part3_2_1_4 : Nat.Partition 10 := mkPart 10 [3, 3, 1, 1, 1, 1] (by decide) (by decide)
theorem part3_2_1_4_parts : part3_2_1_4.parts = ([3, 3, 1, 1, 1, 1] : List ℕ) := by rfl

/-- Partition `[2^4, 1^2]` of `10` (Example 1 gauging factor). -/
def part2_4_1_2 : Nat.Partition 10 := mkPart 10 [2, 2, 2, 2, 1, 1] (by decide) (by decide)
theorem part2_4_1_2_parts : part2_4_1_2.parts = ([2, 2, 2, 2, 1, 1] : List ℕ) := by rfl

/-- Partition `[3, 1^2]` of `5` (Example 3 gauging factor). -/
def part3_1_2 : Nat.Partition 5 := mkPart 5 [3, 1, 1] (by decide) (by decide)
theorem part3_1_2_parts : part3_1_2.parts = ([3, 1, 1] : List ℕ) := by rfl

private def evalPairsList (p b N : ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  (List.range' 2 (N + 1 - 2)).flatMap fun i ↦
    ((List.range' 1 (p - 1)).filter fun k ↦
      i ≤ (L.map (min k)).sum ∧ p < i * p - k * b).map (i, ·)
private def evalSTNum (p b N : ℕ) (L : List ℕ) : ℕ :=
  ((evalPairsList p b N L).map fun x ↦ 2 * (x.1 * p - x.2 * b) - p).sum
private def evalNGList (N : ℕ) (L : List ℕ) : ℕ :=
  (N ^ 2 - ((List.range N).map fun k ↦ (L.filter fun x ↦ decide (k < x)).length ^ 2).sum) / 2
private def evalCUV12p (p b N : ℕ) : ℤ :=
  let r := (evalPairsList p b N (List.replicate N 1)).length
  let rkF := (N - b + Nat.gcd b p - 1) + (N - 1)
  ((2 * r + rkF : ℕ) : ℤ) * ((N : ℤ) * (p : ℤ) - (b : ℤ)) + 2 * (p : ℤ) * (r : ℤ)
private def evalAUV24p (p b N : ℕ) : ℤ :=
  evalCUV12p p b N + 3 * (evalSTNum p b N (List.replicate N 1) : ℤ)
private def evalCIR24p (p b N : ℕ) (L : List ℕ) : ℤ :=
  6 * (evalSTNum p b N L : ℤ) - 2 * (evalAUV24p p b N - 2 * evalCUV12p p b N) -
    2 * (p : ℤ) * (evalNGList N L : ℤ)
private def evalAIR24p (p b N : ℕ) (L : List ℕ) : ℤ :=
  6 * (evalSTNum p b N L : ℤ) - (evalAUV24p p b N - 2 * evalCUV12p p b N) -
    (p : ℤ) * (evalNGList N L : ℤ)

private theorem coulombPairs_eq_evalPairsList (p b N : ℕ) (Y : Nat.Partition N) (L : List ℕ)
    (hY : Y.parts = (L : Multiset ℕ)) : coulombPairs p b N Y = evalPairsList p b N L := by
  have hbox : ∀ k, boxesUpToCol Y k = (L.map (min k)).sum := fun k ↦ by
    rw [boxesUpToCol_def, hY]; simp
  rw [coulombPairs_def, evalPairsList]; simp_rw [hbox]

private theorem shapereTachikawa_eq_div_evalSTNum (p : ℕ) (hp : 0 < p) (b N : ℕ)
    (Y : Nat.Partition N) (L : List ℕ) (hY : Y.parts = (L : Multiset ℕ)) :
    shapereTachikawa (coulombSpectrum p b N Y) =
      ((evalSTNum p b N L : ℤ) : ℚ) / ((4 * p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [shapereTachikawa_def, coulombSpectrum_def, coulombPairs_eq_evalPairsList p b N Y L hY,
    evalSTNum, ← Multiset.map_coe]
  have hmap : (((evalPairsList p b N L : Multiset (ℕ × ℕ)).map fun x ↦
        ((x.1 * p - x.2 * b : ℕ) : ℚ) / (p : ℚ)).map fun Δ : ℚ ↦ 2 * Δ - 1).sum =
      (((evalPairsList p b N L).map fun x ↦ 2 * (x.1 * p - x.2 * b) - p).sum : ℚ) * (p : ℚ)⁻¹ := by
    rw [Multiset.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Nat.cast_multiset_sum,
      Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx ↦ ?_)
    have hgt : p < x.1 * p - x.2 * b := by
      rw [Multiset.mem_coe, ← coulombPairs_eq_evalPairsList p b N Y L hY] at hx
      exact (mem_coulombPairs.mp hx).2.2.2.2.2
    simp only [Function.comp_def]
    rw [Nat.cast_sub (by omega : p ≤ 2 * (x.1 * p - x.2 * b)), Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [hmap, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem ngCount_eq_evalNGList (N : ℕ) (Y : Nat.Partition N) (L : List ℕ)
    (hY : Y.parts = (L : Multiset ℕ)) : ngCount Y = evalNGList N L := by
  rw [ngCount_eq_sum_range, hY, evalNGList]; rfl

private theorem ones_parts_list (N : ℕ) :
    (TauCeti.Nat.Partition.ones N).parts = ((List.replicate N 1 : List ℕ) : Multiset ℕ) := by
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.coe_replicate]

private theorem cCentralChargeUV_eq_div (p : ℕ) (hp : 0 < p) (b N : ℕ) :
    cCentralChargeUV p b N = (evalCUV12p p b N : ℚ) / ((12 * p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hr : adRank p b N (TauCeti.Nat.Partition.ones N) =
      (evalPairsList p b N (List.replicate N 1)).length := by
    rw [adRank_def, coulombSpectrum_def,
      coulombPairs_eq_evalPairsList p b N _ _ (ones_parts_list N), Multiset.coe_card,
      List.length_map]
  rw [cCentralChargeUV_def, hr, manifestFlavourRank_ones, irregFlavourRank_def, deltaMaxUV_def,
    evalCUV12p]; push_cast; field_simp; ring

private theorem aCentralChargeUV_eq_div (p : ℕ) (hp : 0 < p) (b N : ℕ) :
    aCentralChargeUV p b N = (evalAUV24p p b N : ℚ) / ((24 * p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [aCentralChargeUV_def, cCentralChargeUV_eq_div p hp,
    shapereTachikawa_eq_div_evalSTNum p hp b N _ _ (ones_parts_list N), evalAUV24p]
  push_cast; field_simp; ring

private theorem cCentralChargeIR_eq_div (p : ℕ) (hp : 0 < p) (b N : ℕ) (Y : Nat.Partition N)
    (L : List ℕ) (hY : Y.parts = (L : Multiset ℕ)) :
    cCentralChargeIR p b N Y = (evalCIR24p p b N L : ℚ) / ((24 * p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [cCentralChargeIR_def, shapereTachikawa_eq_div_evalSTNum p hp b N Y L hY,
    aCentralChargeUV_eq_div p hp, cCentralChargeUV_eq_div p hp, ngCount_eq_evalNGList N Y L hY,
    evalCIR24p]; push_cast; field_simp; ring

private theorem aCentralChargeIR_eq_div (p : ℕ) (hp : 0 < p) (b N : ℕ) (Y : Nat.Partition N)
    (L : List ℕ) (hY : Y.parts = (L : Multiset ℕ)) :
    aCentralChargeIR p b N Y = (evalAIR24p p b N L : ℚ) / ((24 * p : ℕ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [aCentralChargeIR_def, shapereTachikawa_eq_div_evalSTNum p hp b N Y L hY,
    aCentralChargeUV_eq_div p hp, cCentralChargeUV_eq_div p hp, ngCount_eq_evalNGList N Y L hY,
    evalAIR24p]; push_cast; field_simp; ring

private theorem eq_rat_div {x : ℚ} {a : ℤ} {m : ℕ} (hm : 0 < m)
    (hx : x = (a : ℚ) / (m : ℚ)) (c d : ℤ) (hd : d ≠ 0) (h : a * d = c * (m : ℤ)) :
    x = (c : ℚ) / (d : ℚ) := by
  rw [hx, div_eq_div_iff (Nat.cast_ne_zero.mpr hm.ne') (Int.cast_ne_zero.mpr hd)]
  exact_mod_cast h

/-- **Example 1** ($D_6(\mathfrak{sl}_4, [1^4])$): $c = 37/6$, $a = 47/8$, together with
$k_{\mathfrak{su}(2)}^{(1)} = 16/3$ for $D_3(\mathfrak{sl}_{10}, [2^4, 1^2])$ and
$k_{\mathfrak{su}(2)}^{(2)} = 8/3$ for $D_3(\mathfrak{sl}_2, [1^2])$. -/
theorem example1_centralCharges :
    cCentralChargeUV 6 4 4 = 37 / 6 ∧ aCentralChargeUV 6 4 4 = 47 / 8 ∧
      flavourCentralChargeIR 3 10 10 part2_4_1_2 1 = 16 / 3 ∧
      flavourCentralChargeIR 3 2 2 (TauCeti.Nat.Partition.ones 2) 1 = 8 / 3 := by
  refine ⟨eq_rat_div (by decide) (cCentralChargeUV_eq_div 6 (by decide) 4 4) 37 6
      (by decide) (by decide),
    eq_rat_div (by decide) (aCentralChargeUV_eq_div 6 (by decide) 4 4) 47 8
      (by decide) (by decide), ?_,
    by rw [flavourCentralChargeIR_ones, flavourCentralChargeUV_def]; norm_num⟩
  rw [flavourCentralChargeIR_def, flavourCentralChargeUV_def, kNG_eq_sum_parts, part2_4_1_2_parts]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ngPairCount_def]; norm_num

/-- **Example 2** ($D_6(\mathfrak{sl}_4, [3, 1])$): $c = 7/3$, $a = 9/4$. -/
theorem example2_centralCharges :
    cCentralChargeIR 6 4 4 part3_1 = 7 / 3 ∧ aCentralChargeIR 6 4 4 part3_1 = 9 / 4 :=
  ⟨eq_rat_div (by decide) (cCentralChargeIR_eq_div 6 (by decide) 4 4 part3_1 [3, 1] part3_1_parts)
      7 3 (by decide) (by decide),
    eq_rat_div (by decide) (aCentralChargeIR_eq_div 6 (by decide) 4 4 part3_1 [3, 1] part3_1_parts)
      9 4 (by decide) (by decide)⟩

/-- **Statement discrepancy at L440 (`arXiv:2311.12123v2`)**: on $D_6(\mathfrak{sl}_4, [3, 1])$,
the literal L440 identity $48(a^{\mathrm{UV}} - c^{\mathrm{UV}}) = 48(a^{\mathrm{IR}} -
c^{\mathrm{IR}}) + 2 n_{\mathrm{NG}}$ fails (`-14 ≠ 6`), whereas `- 2 n_{\mathrm{NG}}` holds. -/
theorem erratum_L440_sign_counterexample :
    48 * (aCentralChargeUV 6 4 4 - cCentralChargeUV 6 4 4) = -14 ∧
      48 * (aCentralChargeIR 6 4 4 part3_1 - cCentralChargeIR 6 4 4 part3_1) +
        2 * (ngCount part3_1 : ℚ) = 6 ∧
      48 * (aCentralChargeUV 6 4 4 - cCentralChargeUV 6 4 4) ≠
        48 * (aCentralChargeIR 6 4 4 part3_1 - cCentralChargeIR 6 4 4 part3_1) +
          2 * (ngCount part3_1 : ℚ) ∧
      48 * (aCentralChargeUV 6 4 4 - cCentralChargeUV 6 4 4) =
        48 * (aCentralChargeIR 6 4 4 part3_1 - cCentralChargeIR 6 4 4 part3_1) -
          2 * (ngCount part3_1 : ℚ) := by
  have hUV := example1_centralCharges; have hIR := example2_centralCharges
  have hng : ngCount part3_1 = 5 := by
    rw [ngCount_eq_evalNGList 4 part3_1 [3, 1] part3_1_parts]; decide
  refine ⟨by rw [hUV.1, hUV.2.1]; norm_num, by rw [hIR.1, hIR.2, hng]; norm_num,
    by rw [hUV.1, hUV.2.1, hIR.1, hIR.2, hng]; norm_num, anomalyMatching_repaired 6 4 4 part3_1⟩

/-- **Example 3** ($D_8(\mathfrak{sl}_6, [5, 1])$): $c = 25/6$, $a = 49/12$, with gauging levels
$k_{\mathfrak{su}(2)}^{(1)} = 7/2$ for $D_4(\mathfrak{sl}_5, [3, 1^2])$ and
$k_{\mathfrak{su}(2)}^{(2)} = 9/2$ for $D_4(\mathfrak{sl}_3, [1^3])$. -/
theorem example3_centralCharges :
    cCentralChargeIR 8 6 6 part5_1 = 25 / 6 ∧ aCentralChargeIR 8 6 6 part5_1 = 49 / 12 ∧
      flavourCentralChargeIR 4 5 5 part3_1_2 1 = 7 / 2 ∧ flavourCentralChargeUV 4 3 3 = 9 / 2 := by
  refine ⟨eq_rat_div (by decide)
      (cCentralChargeIR_eq_div 8 (by decide) 6 6 part5_1 [5, 1] part5_1_parts) 25 6
      (by decide) (by decide),
    eq_rat_div (by decide)
      (aCentralChargeIR_eq_div 8 (by decide) 6 6 part5_1 [5, 1] part5_1_parts) 49 12
      (by decide) (by decide), ?_, by rw [flavourCentralChargeUV_def]; norm_num⟩
  rw [flavourCentralChargeIR_def, flavourCentralChargeUV_def, kNG_eq_sum_parts, part3_1_2_parts]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ngPairCount_def]; norm_num

/-- **Example 4** ($D_8(\mathfrak{sl}_4, [2, 1^2])$ and $D_6(\mathfrak{sl}_3, [1^3])$):
$c = 27/4, a = 13/2$ and $c = 19/6, a = 71/24$. -/
theorem example4_centralCharges :
    cCentralChargeIR 8 4 4 part2_1_2 = 27 / 4 ∧ aCentralChargeIR 8 4 4 part2_1_2 = 13 / 2 ∧
      cCentralChargeUV 6 3 3 = 19 / 6 ∧ aCentralChargeUV 6 3 3 = 71 / 24 :=
  ⟨eq_rat_div (by decide)
      (cCentralChargeIR_eq_div 8 (by decide) 4 4 part2_1_2 [2, 1, 1] part2_1_2_parts) 27 4
      (by decide) (by decide),
    eq_rat_div (by decide)
      (aCentralChargeIR_eq_div 8 (by decide) 4 4 part2_1_2 [2, 1, 1] part2_1_2_parts) 13 2
      (by decide) (by decide),
    eq_rat_div (by decide) (cCentralChargeUV_eq_div 6 (by decide) 3 3) 19 6 (by decide) (by decide),
    eq_rat_div (by decide) (aCentralChargeUV_eq_div 6 (by decide) 3 3) 71 24
      (by decide) (by decide)⟩

/-- **Example 5** ($D_3^4(\mathfrak{sl}_5, [1^5]) \cong D_3(\mathfrak{sl}_7, [2, 1^5])$):
both sides yield $c = 65/12$ and $a = 5$. -/
theorem example5_centralCharges :
    cCentralChargeUV 3 4 5 = 65 / 12 ∧ aCentralChargeUV 3 4 5 = 5 ∧
      cCentralChargeIR 3 7 7 part2_1_5 = 65 / 12 ∧ aCentralChargeIR 3 7 7 part2_1_5 = 5 :=
  ⟨eq_rat_div (by decide) (cCentralChargeUV_eq_div 3 (by decide) 4 5) 65 12 (by decide) (by decide),
    (eq_rat_div (by decide) (aCentralChargeUV_eq_div 3 (by decide) 4 5) 5 1
      (by decide) (by decide)).trans (div_one _),
    eq_rat_div (by decide)
      (cCentralChargeIR_eq_div 3 (by decide) 7 7 part2_1_5 [2, 1, 1, 1, 1, 1] part2_1_5_parts)
      65 12 (by decide) (by decide),
    (eq_rat_div (by decide)
      (aCentralChargeIR_eq_div 3 (by decide) 7 7 part2_1_5 [2, 1, 1, 1, 1, 1] part2_1_5_parts)
      5 1 (by decide) (by decide)).trans (div_one _)⟩

/-- **Example 6** ($D_4^2(\mathfrak{sl}_4, [1^4]) \cong D_4(\mathfrak{sl}_{10}, [3^2, 1^4])$):
both sides give $2a - c = 13/2$, and the Type I side gives $c = 22/3$ and $a = 83/12$. -/
theorem example6_centralCharges :
    shapereTachikawa (coulombSpectrum 4 2 4 (TauCeti.Nat.Partition.ones 4)) = 13 / 2 ∧
      shapereTachikawa (coulombSpectrum 4 10 10 part3_2_1_4) = 13 / 2 ∧
      cCentralChargeIR 4 10 10 part3_2_1_4 = 22 / 3 ∧
      aCentralChargeIR 4 10 10 part3_2_1_4 = 83 / 12 :=
  ⟨eq_rat_div (by decide)
      (shapereTachikawa_eq_div_evalSTNum 4 (by decide) 2 4 _ _ (ones_parts_list 4))
      13 2 (by decide) (by decide),
    eq_rat_div (by decide) (shapereTachikawa_eq_div_evalSTNum 4 (by decide) 10 10 part3_2_1_4
      [3, 3, 1, 1, 1, 1] part3_2_1_4_parts) 13 2 (by decide) (by decide),
    eq_rat_div (by decide) (cCentralChargeIR_eq_div 4 (by decide) 10 10 part3_2_1_4
      [3, 3, 1, 1, 1, 1] part3_2_1_4_parts) 22 3 (by decide) (by decide),
    eq_rat_div (by decide) (aCentralChargeIR_eq_div 4 (by decide) 10 10 part3_2_1_4
      [3, 3, 1, 1, 1, 1] part3_2_1_4_parts) 83 12 (by decide) (by decide)⟩

end Benchmarks

end Papers.arxiv_2311_12123
