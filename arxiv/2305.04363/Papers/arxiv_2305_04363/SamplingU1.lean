module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Itai Leigh, Artur Riazanov,
   Dmitry Sokolov, "Sampling and Certifying Symmetric Functions", arXiv:2305.04363,
   https://arxiv.org/abs/2305.04363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_04363.Defs
public import Papers.arxiv_2305_04363.RobustSunflower
import CslibFrontier.Foundations.Data.BitString.Single
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Sampling `U_1^n`

Formalizes Section 3.1 and Theorem 1.3 of *"Sampling and Certifying Symmetric Functions"*
(`arXiv:2305.04363`) under standard Lean axioms, together with shared Harris–FKG conditioning and
term-selection helpers reused by Section 3.2 (`SamplingGeneral.lean`):

## Main results

* `Papers.arxiv_2305_04363.dnf_sampling_U1_nonasymp`: quantitative DNF lower bound for sampling
  `U_1^n`.
* `Papers.arxiv_2305_04363.dnf_sampling_U1_lower_bound`: Theorem 3.1
  (`thm:tildelog-U1-general`, `random.tex:656`).
* `Papers.arxiv_2305_04363.decisionDepth_sampling_U1_lower_bound`: Theorem 1.3 (`thm:U1-main`,
  `random.tex:266`).
-/

public section

namespace Papers.arxiv_2305_04363

open Cslib Cslib.BitString Cslib.Probability.PMF Cslib.Logic.PL Finset
open scoped unitInterval ENNReal Cslib.Probability.PMF

/-! ### Shared Conditioning, Harris–FKG, and Term-Selection Helpers -/

/-- The `i`-th standard basis bit string `e_i ∈ {0, 1}^n` of Hamming weight `1`. -/
def unitBitString {n : ℕ} (i : Fin n) : BitString n :=
  fun j => decide (j = i)

/-- Coordinate evaluation of `unitBitString i`. -/
theorem unitBitString_apply {n : ℕ} (i j : Fin n) :
    unitBitString i j = decide (j = i) := by
  rw [unitBitString]

/-- `unitBitString i` has Hamming weight `1`. -/
theorem weight_unitBitString {n : ℕ} (i : Fin n) : weight (unitBitString i) = 1 := by
  rw [weight]
  have hf : (Finset.univ.filter fun j : Fin n => unitBitString i j = true) = {i} := by
    ext j; simp [unitBitString]
  rw [hf, Finset.card_singleton]

/-- `unitBitString` is injective. -/
theorem unitBitString_injective (n : ℕ) : Function.Injective (@unitBitString n) := by
  intro i j h
  have := congrFun h i
  simpa [unitBitString] using this

/-- The agreement set `{u | y u = ρ u}` pushes uniform `BitString m` to `bernoulliSubsetPMF (1/2)`.
-/
theorem agreeSet_law {m : ℕ} (ρ : BitString m) :
    (uniformOfFintype (BitString m)).map
        (fun y => Finset.univ.filter fun u : Fin m => y u = ρ u) =
      bernoulliSubsetPMF (Fin m) ⟨1 / 2, by norm_num, by norm_num⟩ := by
  let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hfair : bernoulliBoolPMF (Fin m) p_half = uniformOfFintype (BitString m) := by
    rw [bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi]
    simp only [coin_eq_uniformOfFintype (p := p_half) rfl]
    exact pi_uniformOfFintype
  rw [bernoulliSubsetPMF_eq_map, hfair]
  let flip : BitString m ≃ BitString m :=
    { toFun := fun y i => decide (y i = ρ i)
      invFun := fun z i => if z i then ρ i else !ρ i
      left_inv := fun y => funext fun i => by cases hy : y i <;> cases hρ : ρ i <;> simp [hy, hρ]
      right_inv := fun z => funext fun i => by cases hz : z i <;> cases hρ : ρ i <;> simp [hz, hρ] }
  have hflip : (uniformOfFintype (BitString m)).map flip = uniformOfFintype (BitString m) :=
    uniformOfFintype_map_equiv flip
  conv_rhs => rw [← hflip]
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => by ext u; simp [flip])

/-- Key Harris–FKG conditioning lemma: for any `K ⊆ N ⊆ Fin m` and upward-closed event `E`, the
joint probability that a uniformly random subset `U ⊆ Fin m` contains `N` yet misses `E` is at
most `1 - Pr[U ∪ K ∈ E]`. -/
theorem harris_fkg_kernel_miss {m : ℕ} {K N : Finset (Fin m)} (hKN : K ⊆ N)
    {E : Set (Finset (Fin m))} (hE : IsUpperSet E) :
    let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | N ⊆ U ∧ U ∉ E}).toReal ≤
      1 - ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | U ∪ K ∈ E}).toReal := by
  classical
  let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let toSet : BitString m → Finset (Fin m) := fun x => Finset.univ.filter fun u => x u = true
  let pK : Fin m → I := fun u => if u ∈ K then ⟨1, zero_le_one, le_rfl⟩ else p_half
  have hlaw_K : (productBoolPMF pK).map toSet =
      (bernoulliSubsetPMF (Fin m) p_half).map (· ∪ K) := by
    rw [bernoulliSubsetPMF_eq_map, PMF.map_comp]
    have h1 : (bernoulliBoolPMF (Fin m) p_half).map ((· ∪ K) ∘ toSet) =
        ((bernoulliBoolPMF (Fin m) p_half).map fun x u => x u || decide (u ∈ K)).map toSet := by
      rw [PMF.map_comp]
      congr 1 with x : 1
      ext u
      simp [toSet]
    rw [h1]
    congr 1
    rw [bernoulliBoolPMF_eq_product, productBoolPMF_eq_pi, productBoolPMF_eq_pi]
    rw [← pi_map (p := fun _ => coin p_half) (f := fun u b => b || decide (u ∈ K))]
    congr 1 with u : 1
    by_cases hu : u ∈ K
    · simp only [pK, hu, ↓reduceIte, decide_true, Bool.or_true]
      ext b
      rw [PMF.map_apply, coin_apply]
      cases b
      · simp
      · simp only [↓reduceIte, ENNReal.ofReal_one]
        exact (coin p_half).tsum_coe.symm
    · simp only [pK, hu, ↓reduceIte, decide_false, Bool.or_false]
      exact (PMF.map_id (coin p_half)).symm
  -- For any event `A ⊆ BitString m` forcing `x_u = true` on `K`,
  -- `Pr_{1/2}[A] = (1/2)^|K| * Pr_{pK}[A]`.
  have hscale : ∀ A : Set (BitString m), (∀ x ∈ A, ∀ u ∈ K, x u = true) →
      ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure A).toReal =
        (1 / 2 : ℝ) ^ K.card * ((productBoolPMF pK).toOuterMeasure A).toReal := by
    intro A hA
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte]
      rw [bernoulliBoolPMF_eq_product, productBoolPMF_apply_toReal, productBoolPMF_apply_toReal]
      have hK_all : ∀ u ∈ K, x u = true := hA x hx
      have hsplit1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
        (fun u => u ∈ K)
        (fun u => if x u then (p_half : ℝ) else 1 - (p_half : ℝ))).symm
      have hsplit2 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
        (fun u => u ∈ K)
        (fun u => if x u then (pK u : ℝ) else 1 - (pK u : ℝ))).symm
      rw [hsplit1, hsplit2]
      have hfK : Finset.univ.filter (fun u : Fin m => u ∈ K) = K := by ext u; simp
      rw [hfK]
      have h1K : ∏ u ∈ K, (if x u then (p_half : ℝ) else 1 - (p_half : ℝ)) =
          (1 / 2 : ℝ) ^ K.card := by
        rw [Finset.prod_congr (g := fun _ => (1 / 2 : ℝ)) rfl
          (fun u hu => by simp [hK_all u hu, p_half]), Finset.prod_const]
      have h2K : ∏ u ∈ K, (if x u then (pK u : ℝ) else 1 - (pK u : ℝ)) = 1 := by
        rw [Finset.prod_congr (g := fun _ => (1 : ℝ)) rfl
          (fun u hu => by simp [hK_all u hu, pK, hu]), Finset.prod_const_one]
      have hrest :
          ∏ u ∈ Finset.univ.filter (fun u : Fin m => u ∉ K),
              (if x u then (p_half : ℝ) else 1 - (p_half : ℝ)) =
          ∏ u ∈ Finset.univ.filter (fun u : Fin m => u ∉ K),
              (if x u then (pK u : ℝ) else 1 - (pK u : ℝ)) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hnu : u ∉ K := (Finset.mem_filter.1 hu).2
        simp [pK, hnu]
      rw [h1K, h2K, one_mul, hrest]
    · simp [hx]
  let A : Set (BitString m) := {x | N ⊆ toSet x}
  let B : Set (BitString m) := {x | toSet x ∈ E}
  have hmono_toSet : Monotone toSet := fun x y hxy u hu => by
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact le_antisymm (Bool.le_true _) (hu ▸ hxy u)
  have hA_up : IsUpperSet A := fun x y hxy hx => hx.trans (hmono_toSet hxy)
  have hB_up : IsUpperSet B := fun x y hxy hx => hE (hmono_toSet hxy) hx
  have hfkg := harris_fkg_productBoolPMF pK hA_up hB_up
  have hA_K : ∀ x ∈ A, ∀ u ∈ K, x u = true := fun x hx u hu =>
    (Finset.mem_filter.1 (hx (hKN hu))).2
  have hAB_K : ∀ x ∈ A ∩ B, ∀ u ∈ K, x u = true := fun x hx => hA_K x hx.1
  have hscaleA := hscale A hA_K
  have hscaleAB := hscale (A ∩ B) hAB_K
  have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ K.card := by positivity
  have hfkg_scaled :
      ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure A).toReal *
          ((productBoolPMF pK).toOuterMeasure B).toReal ≤
        ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure (A ∩ B)).toReal := by
    rw [hscaleA, hscaleAB, mul_assoc]
    exact mul_le_mul_of_nonneg_left hfkg hpow_nn
  have hdiff_eq :
      ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | N ⊆ U ∧ U ∉ E}).toReal =
        ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure A).toReal -
          ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure (A ∩ B)).toReal := by
    rw [bernoulliSubsetPMF_toOuterMeasure]
    have hpre : toSet ⁻¹' {U | N ⊆ U ∧ U ∉ E} = A \ B := rfl
    rw [hpre]
    have hadd : ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure (A \ B)).toReal +
        ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure (A ∩ B)).toReal =
        ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure A).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    linarith
  have hB_eq : ((productBoolPMF pK).toOuterMeasure B).toReal =
      ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | U ∪ K ∈ E}).toReal := by
    have h1 : (productBoolPMF pK).toOuterMeasure B =
        ((productBoolPMF pK).map toSet).toOuterMeasure E := by
      rw [PMF.toOuterMeasure_map_apply]; rfl
    rw [h1, hlaw_K, PMF.toOuterMeasure_map_apply]
    rfl
  have hA_le1 : ((bernoulliBoolPMF (Fin m) p_half).toOuterMeasure A).toReal ≤ 1 := by
    have := toOuterMeasure_le_one (bernoulliBoolPMF (Fin m) p_half) A
    exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).2 this
  have hB_le1 : ((productBoolPMF pK).toOuterMeasure B).toReal ≤ 1 := by
    have := toOuterMeasure_le_one (productBoolPMF pK) B
    exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).2 this
  dsimp only
  rw [hdiff_eq, ← hB_eq]
  nlinarith

/-- Averaging helper: for a family of consistent terms `t_i` (`i ∈ G`) of width at most `d`,
there exists a global assignment `ρ : BitString m` satisfying at least `|G| / 2^d` of them. -/
theorem exists_assignment_satisfying_many_terms {m n d : ℕ} (G : Finset (Fin n))
    (t : Fin n → Term (Fin m)) (hwidth : ∀ i ∈ G, (t i).length ≤ d)
    (hsat : ∀ i ∈ G, ∃ y : BitString m, (t i).eval y = true) :
    ∃ ρ : BitString m,
      (G.card : ℝ) / (2 : ℝ) ^ d ≤ ((G.filter fun i => (t i).eval ρ = true).card : ℝ) := by
  classical
  have hsum : (2 : ℝ) ^ m * (G.card : ℝ) / (2 : ℝ) ^ d ≤
      ∑ ρ : BitString m, ((G.filter fun i => (t i).eval ρ = true).card : ℝ) := by
    have hswap : ∑ ρ : BitString m, ((G.filter fun i => (t i).eval ρ = true).card : ℝ) =
        ∑ i ∈ G, ((Finset.univ.filter fun ρ : BitString m => (t i).eval ρ = true).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ i ∈ G, (2 : ℝ) ^ m / (2 : ℝ) ^ d ≤
        ((Finset.univ.filter fun ρ : BitString m => (t i).eval ρ = true).card : ℝ) := by
      intro i hi
      obtain ⟨y₀, hy₀⟩ := hsat i hi
      let V : Finset (Fin m) := (t i).toFinset.image Prod.fst
      have hVcard : V.card ≤ d :=
        (Finset.card_image_le).trans ((List.toFinset_card_le (t i)).trans (hwidth i hi))
      have hsub : Finset.univ.filter (fun ρ : BitString m => ∀ u ∈ V, ρ u = y₀ u) ⊆
          Finset.univ.filter (fun ρ : BitString m => (t i).eval ρ = true) := by
        intro ρ hρ
        have hagree := (Finset.mem_filter.1 hρ).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Term.eval_eq_true_iff _ _).2 fun l hl => ?_⟩
        have hlV : l.1 ∈ V := Finset.mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩
        rw [hagree l.1 hlV]
        exact (Term.eval_eq_true_iff _ _).1 hy₀ l hl
      let e : {ρ : BitString m // ∀ u ∈ V, ρ u = y₀ u} ≃ ({u : Fin m // u ∉ V} → Bool) :=
        { toFun := fun ρ u => ρ.1 u.1
          invFun := fun g => ⟨fun u => if hu : u ∈ V then y₀ u else g ⟨u, hu⟩,
            fun u hu => by simp [hu]⟩
          left_inv := fun ⟨ρ, hρ⟩ => Subtype.ext (funext fun u => by
            by_cases hu : u ∈ V <;> simp [hu, hρ])
          right_inv := fun g => funext fun ⟨u, hu⟩ => by simp [hu] }
      have hcount : (Finset.univ.filter fun ρ : BitString m => ∀ u ∈ V, ρ u = y₀ u).card =
          2 ^ (m - V.card) := by
        have h1 : (Finset.univ.filter fun ρ : BitString m => ∀ u ∈ V, ρ u = y₀ u).card =
            Fintype.card {ρ : BitString m // ∀ u ∈ V, ρ u = y₀ u} := (Fintype.card_subtype _).symm
        rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      have hge : 2 ^ (m - V.card) ≤
          (Finset.univ.filter fun ρ : BitString m => (t i).eval ρ = true).card :=
        hcount ▸ Finset.card_le_card hsub
      have hVle : V.card ≤ m := (Finset.card_le_univ V).trans_eq (Fintype.card_fin m)
      have hpow : (2 : ℝ) ^ m / (2 : ℝ) ^ d ≤ ((2 ^ (m - V.card) : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact hpow.trans (Nat.cast_le.2 hge)
    calc (2 : ℝ) ^ m * (G.card : ℝ) / (2 : ℝ) ^ d
        = ∑ _i ∈ G, ((2 : ℝ) ^ m / (2 : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ G, ((Finset.univ.filter fun ρ : BitString m => (t i).eval ρ = true).card : ℝ) :=
          Finset.sum_le_sum hterm
  obtain ⟨ρ, -, hρ_max⟩ := Finset.univ.exists_max_image
    (fun ρ : BitString m => ((G.filter fun i => (t i).eval ρ = true).card : ℝ))
    Finset.univ_nonempty
  refine ⟨ρ, ?_⟩
  have hle : ∑ ρ' : BitString m, ((G.filter fun i => (t i).eval ρ' = true).card : ℝ) ≤
      (2 : ℝ) ^ m * ((G.filter fun i => (t i).eval ρ = true).card : ℝ) := by
    calc _ ≤ ∑ _ρ' : BitString m, ((G.filter fun i => (t i).eval ρ = true).card : ℝ) :=
          Finset.sum_le_sum fun ρ' _ => hρ_max ρ' (Finset.mem_univ _)
      _ = (2 : ℝ) ^ m * ((G.filter fun i => (t i).eval ρ = true).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [mul_div_assoc] at hsum
  nlinarith

/-- If a term `t` is satisfied by `ρ`, then `t.eval y = true` iff the variable support of `t` is
contained in the agreement set `{u | y u = ρ u}`. -/
theorem term_eval_eq_true_iff_vars_subset_agree {m : ℕ} {t : Term (Fin m)}
    {ρ : BitString m} (hρ : t.eval ρ = true) (y : BitString m) :
    t.eval y = true ↔
      (t.toFinset.image Prod.fst) ⊆ Finset.univ.filter (fun u : Fin m => y u = ρ u) := by
  rw [Term.eval_eq_true_iff] at hρ ⊢
  constructor
  · intro hy u hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
    have hl' : l ∈ t := List.mem_toFinset.1 hl
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hy l hl').trans (hρ l hl').symm⟩
  · intro hsub l hl
    have hu : l.1 ∈ t.toFinset.image Prod.fst := Finset.mem_image.2 ⟨l, List.mem_toFinset.2 hl, rfl⟩
    have heq : y l.1 = ρ l.1 := (Finset.mem_filter.1 (hsub hu)).2
    exact heq.trans (hρ l hl)

/-! ### Section 3.1: Sampling `U_1^n` (Theorems 3.1 and 1.3) -/

/-- **Non-asymptotic core of Theorem 3.1**: If `f : {0, 1}^m → {0, 1}^n` (`n ≥ 2`) has a
`(s, d)`-DNF representation (`d ≥ 1`), then for every `ε ∈ (0, 1 / 4)` satisfying
`2 * s * ε < 1 / n^2`,
`Δ(f(Y), U_1^n) ≥ 1 - d * (8 * B * log(d / ε))^d / n - 1 / n`. -/
theorem dnf_sampling_U1_nonasymp {m n s d : ℕ} (hn2 : 2 ≤ n) (hd1 : 1 ≤ d)
    {f : BitString m → BitString n} (hrep : HasDNFRep s d f)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hεs : 2 * (s : ℝ) * ε < 1 / (n : ℝ) ^ 2) :
    1 - (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d / (n : ℝ) - 1 / (n : ℝ) ≤
      dist (sampledDist f) (uniformSlice n 1 (by omega)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let G : Finset (Fin n) := Finset.univ.filter fun i =>
    1 / (n : ℝ) ^ 2 ≤ (sampledDist f (unitBitString i)).toReal
  -- Step 1: lower bound `dist` in terms of `|G|`.
  have hdist_ge : 1 - (G.card : ℝ) / (n : ℝ) - 1 / (n : ℝ) ≤
      dist (sampledDist f) (uniformSlice n 1 (by omega)) := by
    let E : Set (BitString n) := {x | ∃ i ∉ G, x = unitBitString i}
    have htv :=
      abs_toOuterMeasure_toReal_sub_le_dist (sampledDist f) (uniformSlice n 1 (by omega)) E
    have hU : ((uniformSlice n 1 (by omega)).toOuterMeasure E).toReal =
        ((n - G.card : ℕ) : ℝ) / (n : ℝ) := by
      rw [uniformSlice_eq_uniformOfFinset, toOuterMeasure_uniformOfFinset_toReal, card_weightLayer,
        Nat.choose_one_right]
      have hf : (weightLayer n 1).filter (fun x => x ∈ E) = Gᶜ.image unitBitString := by
        ext x
        simp only [Finset.mem_filter, mem_weightLayer, Set.mem_ofPred_eq, E, Finset.mem_image,
          Finset.mem_compl]
        constructor
        · rintro ⟨_, i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨weight_unitBitString i, i, hi, rfl⟩
      rw [hf, Finset.card_image_of_injective _ (unitBitString_injective n), Finset.card_compl,
        Fintype.card_fin]
    have hX : ((sampledDist f).toOuterMeasure E).toReal ≤
        ((n - G.card : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
      rw [toOuterMeasure_apply_toReal]
      refine le_of_eq_of_le (b := ∑ i ∈ Gᶜ, (sampledDist f (unitBitString i)).toReal) ?_ ?_
      · trans (∑ x ∈ Finset.univ.filter (fun x : BitString n => x ∈ E), (sampledDist f x).toReal)
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ E <;> simp [h]
        · have hf : Finset.univ.filter (fun x : BitString n => x ∈ E) =
              Gᶜ.image unitBitString := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, E,
              Finset.mem_image, Finset.mem_compl]
            tauto
          rw [hf, Finset.sum_image (fun a _ b _ h => unitBitString_injective n h)]
      · calc ∑ i ∈ Gᶜ, (sampledDist f (unitBitString i)).toReal
            ≤ ∑ _i ∈ Gᶜ, (1 / (n : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hnot : i ∉ G := Finset.mem_compl.1 hi
              have hlt : (sampledDist f (unitBitString i)).toReal < 1 / (n : ℝ) ^ 2 := by
                simpa [G] using hnot
              exact hlt.le
          _ = (Gᶜ.card : ℝ) * (1 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((n - G.card : ℕ) : ℝ) / (n : ℝ) ^ 2 := by
              rw [Finset.card_compl, Fintype.card_fin]; ring
    have hGle : G.card ≤ n := (Finset.card_le_univ G).trans_eq (Fintype.card_fin n)
    have hcast : ((n - G.card : ℕ) : ℝ) = (n : ℝ) - (G.card : ℝ) := Nat.cast_sub hGle
    rw [hcast] at hU hX
    have hdiff : 1 - (G.card : ℝ) / (n : ℝ) - 1 / (n : ℝ) ≤
        ((n : ℝ) - (G.card : ℝ)) / (n : ℝ) - ((n : ℝ) - (G.card : ℝ)) / (n : ℝ) ^ 2 := by
      have h1 : ((n : ℝ) - (G.card : ℝ)) / (n : ℝ) = 1 - (G.card : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      have h2 : ((n : ℝ) - (G.card : ℝ)) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have hGnn : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
        nlinarith
      linarith
    have habs : ((uniformSlice n 1 (by omega)).toOuterMeasure E).toReal -
        ((sampledDist f).toOuterMeasure E).toReal ≤
        |((sampledDist f).toOuterMeasure E).toReal -
          ((uniformSlice n 1 (by omega)).toOuterMeasure E).toReal| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  -- Step 2: show `|G| ≤ d * (8 * B * log (d / ε))^d`.
  suffices hG_le : (G.card : ℝ) ≤ (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d by
    have hdiv : (G.card : ℝ) / (n : ℝ) ≤
        (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d / (n : ℝ) :=
      div_le_div_of_nonneg_right hG_le hn_pos.le
    linarith
  -- For each `i ∈ G`, pick the likeliest term `t_max i` of the DNF for output bit `i`.
  have hterm_exists : ∀ i ∈ G, ∃ t : Term (Fin m),
      t.length ≤ d ∧
      (∀ y : BitString m, t.eval y = true → f y i = true) ∧
      1 / (n : ℝ) ^ 2 ≤ (s : ℝ) *
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | f y = unitBitString i ∧ t.eval y = true}).toReal := by
    intro i hi
    obtain ⟨φ, hφlen, hφw, hφeval⟩ := hasDNFRep_iff.1 hrep i
    have hgood : 1 / (n : ℝ) ^ 2 ≤ (sampledDist f (unitBitString i)).toReal :=
      (Finset.mem_filter.1 hi).2
    have hcov : {y : BitString m | f y = unitBitString i} ⊆
        ⋃ t ∈ φ.toFinset, {y : BitString m | f y = unitBitString i ∧ t.eval y = true} := by
      intro y hy
      have hfi : f y i = true := by rw [hy]; simp [unitBitString]
      rw [← hφeval y, DNF.eval_eq_true_iff] at hfi
      obtain ⟨t, htφ, hty⟩ := hfi
      exact Set.mem_biUnion (List.mem_toFinset.2 htφ) ⟨hy, hty⟩
    have hprob_eq : (sampledDist f (unitBitString i)).toReal =
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i}).toReal := by
      rw [sampledDist_eq_map]
      have h1 : ((uniformOfFintype (BitString m)).map f (unitBitString i)) =
          ((uniformOfFintype (BitString m)).map f).toOuterMeasure {unitBitString i} := by
        simp
      rw [h1, PMF.toOuterMeasure_map_apply]
      rfl
    have hne : φ.toFinset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i}).toReal = 0 := by
        have hsub : {y : BitString m | f y = unitBitString i} ⊆ ∅ := by simpa [hemp] using hcov
        have heq : {y : BitString m | f y = unitBitString i} = ∅ :=
          Set.eq_empty_of_subset_empty hsub
        simp [heq]
      rw [hprob_eq, h0] at hgood
      have : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    obtain ⟨t₀, ht₀mem, ht₀max⟩ := φ.toFinset.exists_max_image
      (fun t => ((uniformOfFintype (BitString m)).toOuterMeasure
        {y : BitString m | f y = unitBitString i ∧ t.eval y = true}).toReal) hne
    have ht₀φ : t₀ ∈ φ := List.mem_toFinset.1 ht₀mem
    refine ⟨t₀, hφw t₀ ht₀φ, fun y hy => by
        rw [← hφeval y]; exact (DNF.eval_eq_true_iff y φ).2 ⟨t₀, ht₀φ, hy⟩, ?_⟩
    have hsum : ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i}).toReal ≤
        (s : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i ∧ t₀.eval y = true}).toReal := by
      calc _ ≤ ((uniformOfFintype (BitString m)).toOuterMeasure
                (⋃ t ∈ φ.toFinset, {y | f y = unitBitString i ∧ t.eval y = true})).toReal :=
              ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                ((uniformOfFintype _).toOuterMeasure.mono hcov)
        _ ≤ ∑ t ∈ φ.toFinset, ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | f y = unitBitString i ∧ t.eval y = true}).toReal :=
              toOuterMeasure_toReal_biUnion_finset_le _ _ _
        _ ≤ ∑ _t ∈ φ.toFinset, ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | f y = unitBitString i ∧ t₀.eval y = true}).toReal :=
              Finset.sum_le_sum ht₀max
        _ = (φ.toFinset.card : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | f y = unitBitString i ∧ t₀.eval y = true}).toReal := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
                {y | f y = unitBitString i ∧ t₀.eval y = true}).toReal := by
              refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
              exact_mod_cast (List.toFinset_card_le φ).trans hφlen
    linarith
  let tmax (i : Fin n) : Term (Fin m) :=
    if hi : i ∈ G then (hterm_exists i hi).choose else []
  have htmax_spec : ∀ i ∈ G,
      (tmax i).length ≤ d ∧
      (∀ y : BitString m, (tmax i).eval y = true → f y i = true) ∧
      1 / (n : ℝ) ^ 2 ≤ (s : ℝ) *
        ((uniformOfFintype (BitString m)).toOuterMeasure
          {y | f y = unitBitString i ∧ (tmax i).eval y = true}).toReal := by
    intro i hi
    simp only [tmax, dite_eq_left hi]
    exact (hterm_exists i hi).choose_spec
  have htmax_sat : ∀ i ∈ G, ∃ y : BitString m, (tmax i).eval y = true := by
    intro i hi
    by_contra hno
    push Not at hno
    have hemp : {y : BitString m | f y = unitBitString i ∧ (tmax i).eval y = true} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; exact hno y
    have hbd := (htmax_spec i hi).2.2
    simp [hemp] at hbd
    have : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
    linarith
  obtain ⟨ρ, hρ_card⟩ :=
    exists_assignment_satisfying_many_terms G tmax (fun i hi => (htmax_spec i hi).1) htmax_sat
  let T : Finset (Fin n) := G.filter fun i => (tmax i).eval ρ = true
  let N (i : Fin n) : Finset (Fin m) := (tmax i).toFinset.image Prod.fst
  -- Every `i, j ∈ T` with `i ≠ j` have `N i ≠ N j`, and if some `N i = ∅` then `T.card ≤ 1`.
  have hN_inj : Set.InjOn N T := by
    intro i hi j hj heq
    by_contra hne
    have hiG : i ∈ G := (Finset.mem_filter.1 hi).1
    have hjG : j ∈ G := (Finset.mem_filter.1 hj).1
    have hiρ : (tmax i).eval ρ = true := (Finset.mem_filter.1 hi).2
    have hjρ : (tmax j).eval ρ = true := (Finset.mem_filter.1 hj).2
    have hemp : {y : BitString m | f y = unitBitString i ∧ (tmax i).eval y = true} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hfy hti
      have hsub : N i ⊆ Finset.univ.filter fun u : Fin m => y u = ρ u :=
        (term_eval_eq_true_iff_vars_subset_agree hiρ y).1 hti
      have hsub' : N j ⊆ Finset.univ.filter fun u : Fin m => y u = ρ u := heq ▸ hsub
      have htj : (tmax j).eval y = true :=
        (term_eval_eq_true_iff_vars_subset_agree hjρ y).2 hsub'
      have hfj : f y j = true := (htmax_spec j hjG).2.1 y htj
      rw [hfy] at hfj
      have : j = i := by simpa [unitBitString] using hfj
      exact hne this.symm
    have hbd := (htmax_spec i hiG).2.2
    simp [hemp] at hbd
    have : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
    linarith
  -- Show `|T| < d * (4 * B * log (d / ε))^d`.
  have hT_lt : (T.card : ℝ) ≤ (d : ℝ) * (4 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d := by
    by_contra hgt
    push Not at hgt
    have hbase_ge1 : (1 : ℝ) ≤ (d : ℝ) * (4 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d := by
      have hde2 : (2 : ℝ) ≤ (d : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) < 2 := by
          have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
          rw [abs_le] at h
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          norm_num at h; linarith
        rw [← Real.log_exp (1 / 2 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) this
      have hlog : (1 / 2 : ℝ) < Real.log ((d : ℝ) / ε) :=
        lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hde2)
      have h1 : (1 : ℝ) ≤ 4 * sunflowerConst * Real.log ((d : ℝ) / ε) := by
        rw [sunflowerConst_eq]; nlinarith
      have hpow : (1 : ℝ) ≤ (4 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d :=
        one_le_pow₀ h1
      have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith
    have hT_ge2 : 2 ≤ T.card := by
      have : (1 : ℝ) < (T.card : ℝ) := lt_of_le_of_lt hbase_ge1 hgt
      have : 1 < T.card := by exact_mod_cast this
      omega
    -- No `i ∈ T` has `N i = ∅`, else every `j ∈ T \ {i}` would have `Pr[f y = e_j] = 0`.
    have hN_ne : ∀ i ∈ T, (N i).Nonempty := by
      intro i hi
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) i
      have hjG : j ∈ G := (Finset.mem_filter.1 hj).1
      have hiG : i ∈ G := (Finset.mem_filter.1 hi).1
      have hiρ : (tmax i).eval ρ = true := (Finset.mem_filter.1 hi).2
      have hemp_ev : {y : BitString m | f y = unitBitString j ∧ (tmax j).eval y = true} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hfy _
        have hsub0 : N i ⊆ Finset.univ.filter fun u : Fin m => y u = ρ u := by
          rw [hemp]; exact Finset.empty_subset _
        have hti : (tmax i).eval y = true :=
          (term_eval_eq_true_iff_vars_subset_agree hiρ y).2 hsub0
        have hfi : f y i = true := (htmax_spec i hiG).2.1 y hti
        rw [hfy] at hfi
        have : i = j := by simpa [unitBitString] using hfi
        exact hji this.symm
      have hbd := (htmax_spec j hjG).2.2
      simp [hemp_ev] at hbd
      have : (0 : ℝ) < 1 / (n : ℝ) ^ 2 := by positivity
      linarith
    let ℱ : Finset (Finset (Fin m)) := T.image N
    have hℱ_card : ℱ.card = T.card := Finset.card_image_of_injOn hN_inj
    have hℱ_ne : ∀ S ∈ ℱ, S.Nonempty := by
      intro S hS; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS; exact hN_ne i hi
    have hℱ_le : ∀ S ∈ ℱ, S.card ≤ d := by
      intro S hS; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      exact (Finset.card_image_le).trans
        ((List.toFinset_card_le _).trans (htmax_spec i (Finset.mem_filter.1 hi).1).1)
    let p_qtr : I := ⟨1 / 4, by norm_num, by norm_num⟩
    have hℱ_big : (d : ℝ) * (sunflowerConst * Real.log ((d : ℝ) / ε) / (p_qtr : ℝ)) ^ d ≤
        (ℱ.card : ℝ) := by
      rw [hℱ_card]
      have hpq : (p_qtr : ℝ) = 1 / 4 := rfl
      rw [hpq]
      have heq : sunflowerConst * Real.log ((d : ℝ) / ε) / (1 / 4 : ℝ) =
          4 * sunflowerConst * Real.log ((d : ℝ) / ε) := by ring
      rw [heq]
      exact hgt.le
    obtain ⟨𝒮, h𝒮sub, h𝒮sf⟩ := exists_robustSunflower_nonempty hd1 (p := p_qtr)
      (by norm_num) (by norm_num) hε0 (by linarith) hℱ_ne hℱ_le hℱ_big
    obtain ⟨h𝒮ne, hKnotin, h𝒮prob⟩ := isRobustSunflower_iff.1 h𝒮sf
    have ⟨A₀, hA₀⟩ := h𝒮ne
    obtain ⟨i₀, hi₀T, hi₀eq⟩ := Finset.mem_image.1 (h𝒮sub hA₀)
    have hi₀G : i₀ ∈ G := (Finset.mem_filter.1 hi₀T).1
    have hi₀ρ : (tmax i₀).eval ρ = true := (Finset.mem_filter.1 hi₀T).2
    -- Apply Lemma 2.5 (`robustSunflower_erase`) to remove petal `A₀ = N i₀`.
    obtain ⟨h𝒮'ne, hkern', hSF'⟩ := robustSunflower_erase (p := p_qtr)
      (by change (1 / 4 : ℝ) + ε < 1 / 2; linarith) hε0.le h𝒮ne hKnotin h𝒮prob A₀
    obtain ⟨_, _, hprob'⟩ := isRobustSunflower_iff.1 hSF'
    let K := setFamilyKernel 𝒮 h𝒮ne
    let p_half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hp2_eq : (⟨2 * (p_qtr : ℝ), by norm_num, by norm_num⟩ : I) = p_half := by
      apply Subtype.ext; change 2 * (1 / 4 : ℝ) = 1 / 2; norm_num
    rw [hkern', hp2_eq] at hprob'
    let E : Set (Finset (Fin m)) := {U | ∃ A ∈ 𝒮.erase A₀, A ⊆ U}
    have hE_up : IsUpperSet E := by
      rintro U₁ U₂ h12 ⟨A, hA, hAU⟩
      exact ⟨A, hA, hAU.trans h12⟩
    have hfkg := harris_fkg_kernel_miss (setFamilyKernel_subset h𝒮ne hA₀) hE_up
    have hmiss_le :
        ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | A₀ ⊆ U ∧ U ∉ E}).toReal ≤
          2 * ε := by
      have heq : {U : Finset (Fin m) | U ∪ K ∈ E} =
          {U : Finset (Fin m) | ∃ A ∈ 𝒮.erase A₀, A ⊆ U ∪ K} := rfl
      rw [heq] at hfkg
      linarith
    -- Every `y` with `f y = e_{i₀} ∧ (tmax i₀).eval y = true` maps under `agreeSet` into
    -- `{U | A₀ ⊆ U ∧ U ∉ E}`.
    let agree : BitString m → Finset (Fin m) := fun y =>
      Finset.univ.filter fun u : Fin m => y u = ρ u
    have hsub_ev : {y : BitString m | f y = unitBitString i₀ ∧ (tmax i₀).eval y = true} ⊆
        agree ⁻¹' {U | A₀ ⊆ U ∧ U ∉ E} := by
      rintro y ⟨hfy, ht0⟩
      refine ⟨hi₀eq ▸ (term_eval_eq_true_iff_vars_subset_agree hi₀ρ y).1 ht0, ?_⟩
      rintro ⟨A, hA, hAU⟩
      have hA_ne : A ≠ A₀ := (Finset.mem_erase.1 hA).1
      have hA_mem : A ∈ 𝒮 := (Finset.mem_erase.1 hA).2
      obtain ⟨j, hjT, hjeq⟩ := Finset.mem_image.1 (h𝒮sub hA_mem)
      have hji₀ : j ≠ i₀ := fun heq => hA_ne (hjeq.symm.trans (heq ▸ hi₀eq))
      have hjG : j ∈ G := (Finset.mem_filter.1 hjT).1
      have hjρ : (tmax j).eval ρ = true := (Finset.mem_filter.1 hjT).2
      have hsub' : N j ⊆ agree y := hjeq.symm ▸ hAU
      have htj : (tmax j).eval y = true :=
        (term_eval_eq_true_iff_vars_subset_agree hjρ y).2 hsub'
      have hfj : f y j = true := (htmax_spec j hjG).2.1 y htj
      rw [hfy] at hfj
      have : j = i₀ := by simpa [unitBitString] using hfj
      exact hji₀ this
    have hprob_le : ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i₀ ∧ (tmax i₀).eval y = true}).toReal ≤ 2 * ε := by
      calc _ ≤ (((uniformOfFintype (BitString m)).map agree).toOuterMeasure
                {U | A₀ ⊆ U ∧ U ∉ E}).toReal := by
              rw [PMF.toOuterMeasure_map_apply]
              exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                ((uniformOfFintype _).toOuterMeasure.mono hsub_ev)
        _ = ((bernoulliSubsetPMF (Fin m) p_half).toOuterMeasure {U | A₀ ⊆ U ∧ U ∉ E}).toReal := by
              rw [agreeSet_law ρ]
        _ ≤ 2 * ε := hmiss_le
    have hbd := (htmax_spec i₀ hi₀G).2.2
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hmul : (s : ℝ) * ((uniformOfFintype (BitString m)).toOuterMeasure
          {y : BitString m | f y = unitBitString i₀ ∧ (tmax i₀).eval y = true}).toReal ≤
        2 * (s : ℝ) * ε := by nlinarith
    linarith
  -- Conclude `|G| ≤ 2^d * |T| ≤ d * (8 * B * log (d / ε))^d`.
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hG_from_T : (G.card : ℝ) ≤ (2 : ℝ) ^ d * (T.card : ℝ) := by
    have := (div_le_iff₀ h2d_pos).1 hρ_card
    linarith
  calc (G.card : ℝ) ≤ (2 : ℝ) ^ d * (T.card : ℝ) := hG_from_T
    _ ≤ (2 : ℝ) ^ d * ((d : ℝ) * (4 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d) :=
        mul_le_mul_of_nonneg_left hT_lt h2d_pos.le
    _ = (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ d) (d : ℝ), mul_assoc, ← mul_pow]
        congr 2; ring

private theorem log_le_rpow_const {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      Real.log (C * Real.log (n : ℝ)) ≤ (3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) := by
  let M : ℝ := Real.exp (Real.exp (2 * Real.log C))
  refine ⟨max 16 (Nat.ceil M + 1), le_max_left _ _, fun n hn => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hMlt : M < (n : ℝ) := by
    have h1 : (Nat.ceil M : ℝ) < (n : ℝ) := by
      have : Nat.ceil M + 1 ≤ n := le_trans (le_max_right _ _) hn
      have : (Nat.ceil M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    exact lt_of_le_of_lt (Nat.le_ceil M) h1
  have hlogn_gt : Real.exp (2 * Real.log C) < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hMlt
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos _) hlogn_gt
  have hloglog_gt : 2 * Real.log C < Real.log (Real.log (n : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos _) hlogn_gt
    rwa [Real.log_exp] at this
  rw [Real.log_mul hC.ne' hlogn_pos.ne']
  linarith

private theorem dist_pure_uniformSlice_one {n : ℕ} (hn : 2 ≤ n) (y : BitString n) :
    1 - 1 / (n : ℝ) ≤ dist (PMF.pure y) (uniformSlice n 1 (by omega)) := by
  rw [dist_pure_left, uniformSlice_apply, Nat.choose_one_right]
  split_ifs
  · simp [ENNReal.toReal_inv, one_div]
  · simp only [ENNReal.toReal_zero, sub_zero]
    have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith

/-- **Theorem 3.1 (`thm:tildelog-U1-general`, `random.tex:656`)**: For every `κ > 0`, there exist
constants `τ > 0`, `c > 0`, and `N₀ ≥ 1` such that for all `n ≥ N₀`, every `(s, d)`-DNF sampler
with `s ≤ κ * n^κ` and `d ≤ τ * log n / log log n` produces a distribution at statistical distance
at least `1 - n^(-c)` from `U_1^n`. -/
theorem dnf_sampling_U1_lower_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ (τ c : ℝ) (N₀ : ℕ), 0 < τ ∧ 0 < c ∧
      ∀ (n : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
        ∀ (m s d : ℕ) (f : BitString m → BitString n),
          HasDNFRep s d f →
          (s : ℝ) ≤ κ * (n : ℝ) ^ κ →
          (d : ℝ) ≤ τ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
          1 - (n : ℝ) ^ (-c) ≤ dist (sampledDist f) (uniformSlice n 1 hn1) := by
  classical
  let K : ℝ := κ + 4
  let C : ℝ := 8 * sunflowerConst * K
  have hK_pos : 0 < K := by positivity
  have hC_pos : 0 < C := by have := sunflowerConst_pos; positivity
  obtain ⟨N₁, hN₁16, hlogC⟩ := log_le_rpow_const hC_pos
  let N₀ : ℕ :=
    max (max N₁ (Nat.ceil (4 * κ) + 1)) (max 1600 (Nat.ceil (Real.exp (Real.exp 4)) + 1))
  refine ⟨1 / 4, 1 / 4, N₀, by norm_num, by norm_num, fun n hn1 hn m s d f hrep hs hd => ?_⟩
  have hn16 : 16 ≤ n := le_trans (by norm_num : 16 ≤ 1600)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlogn_gt : (4 : ℝ) < Real.log (n : ℝ) := by
    have hexp : Real.exp (Real.exp 4) < (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp 4)) + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp (Real.exp 4))]
    have hlog1 := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog1
    have h4 : (4 : ℝ) < Real.exp 4 := by
      have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
      linarith
    linarith
  have hloglog_gt : (4 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    have hexp : Real.exp (Real.exp 4) < (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (Real.exp 4)) + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (Real.exp (Real.exp 4))]
    have h1 := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at h1
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  -- Handle `d = 0` or `s = 0` directly: every output bit is constant, so `sampledDist f` is pure.
  by_cases hds : d = 0 ∨ s = 0
  · have hconst : ∃ y₀ : BitString n, ∀ x : BitString m, f x = y₀ := by
      refine ⟨f (fun _ => false), fun x => funext fun j => ?_⟩
      obtain ⟨φ, hφlen, hφw, hφeval⟩ := hasDNFRep_iff.1 hrep j
      rw [← hφeval x, ← hφeval (fun _ => false)]
      rcases hds with rfl | rfl
      · have hnil : ∀ t ∈ φ, t = [] := fun t ht =>
          List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hφw t ht))
        cases φ with
        | nil => rfl
        | cons t ts =>
          have ht : t = [] := hnil t (by simp)
          simp [ht]
      · have hφnil : φ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hφlen)
        simp [hφnil]
    obtain ⟨y₀, hy₀⟩ := hconst
    have hpure : sampledDist f = PMF.pure y₀ := by
      rw [sampledDist_eq_map]
      ext z
      rw [PMF.map_apply]
      have : ∀ x : BitString m, f x = z ↔ y₀ = z := fun x => by rw [hy₀ x]
      by_cases hzy : z = y₀
      · subst hzy
        simp only [hy₀, ↓reduceIte, PMF.pure_apply_self]
        exact (uniformOfFintype (BitString m)).tsum_coe
      · have : ∀ x : BitString m, z ≠ f x := fun x => by rw [hy₀ x]; exact hzy
        simp [this, PMF.pure_apply, hzy]
    rw [hpure]
    have h1 := dist_pure_uniformSlice_one hn2 y₀
    have hpow : (1 : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    linarith
  push Not at hds
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hds.1
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hds.2
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs1
  let ε : ℝ := 1 / (4 * (s : ℝ) * (n : ℝ) ^ 2)
  have hε0 : 0 < ε := by positivity
  have hε4 : ε < 1 / 4 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hs1R : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hn16R : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    nlinarith
  have hεs : 2 * (s : ℝ) * ε < 1 / (n : ℝ) ^ 2 := by
    dsimp [ε]
    have h1 : 2 * (s : ℝ) * (1 / (4 * (s : ℝ) * (n : ℝ) ^ 2)) = 1 / (2 * (n : ℝ) ^ 2) := by
      field_simp [hs_pos.ne', hn_pos.ne']; ring
    rw [h1]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    linarith
  have hcore := dnf_sampling_U1_nonasymp hn2 hd1 hrep hε0 hε4 hεs
  -- Bound `d / ε ≤ n ^ (κ + 4)`.
  have hd_le_log : (d : ℝ) ≤ Real.log (n : ℝ) := by
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by positivity
    have h1 : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      div_le_self (by linarith) (by linarith)
    have hhd : (d : ℝ) ≤ (1 / 4 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      rwa [mul_div_assoc] at hd
    linarith
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hn_pos; linarith
    linarith
  have h4κ : 4 * κ ≤ (n : ℝ) := by
    have h1 : Nat.ceil (4 * κ) + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have h2 : (Nat.ceil (4 * κ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (4 * κ)]
  have hde_le : (d : ℝ) / ε ≤ (n : ℝ) ^ K := by
    have heq : (d : ℝ) / ε = 4 * (d : ℝ) * (s : ℝ) * (n : ℝ) ^ 2 := by
      dsimp [ε]; field_simp [hs_pos.ne', hn_pos.ne']
    rw [heq]
    calc 4 * (d : ℝ) * (s : ℝ) * (n : ℝ) ^ 2
        ≤ 4 * (n : ℝ) * (κ * (n : ℝ) ^ κ) * (n : ℝ) ^ 2 := by
          gcongr
      _ = (4 * κ) * ((n : ℝ) ^ κ * (n : ℝ) ^ (3 : ℝ)) := by
          rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ κ * (n : ℝ) ^ (3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right h4κ (by positivity)
      _ = (n : ℝ) ^ K := by
          dsimp [K]
          rw [← Real.rpow_add hn_pos, ← Real.rpow_one_add' hn_pos.le (by positivity)]
          congr 1; ring
  have hlog_de : Real.log ((d : ℝ) / ε) ≤ K * Real.log (n : ℝ) := by
    calc Real.log ((d : ℝ) / ε) ≤ Real.log ((n : ℝ) ^ K) :=
          Real.log_le_log (by positivity) hde_le
      _ = K * Real.log (n : ℝ) := Real.log_rpow hn_pos K
  -- Bound `d * (8 * B * log (d / ε))^d ≤ n ^ (1 / 2)`.
  have hbase_le : 8 * sunflowerConst * Real.log ((d : ℝ) / ε) ≤ C * Real.log (n : ℝ) := by
    dsimp [C]
    have hB := sunflowerConst_pos
    nlinarith
  have hnum_le : (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d ≤
      (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog_base_pos : 0 < 8 * sunflowerConst * Real.log ((d : ℝ) / ε) := by
      have hde2 : (2 : ℝ) ≤ (d : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      have hlog : 0 < Real.log ((d : ℝ) / ε) := Real.log_pos (by linarith)
      have hB := sunflowerConst_pos
      positivity
    have hClog_gt : 1 < C * Real.log (n : ℝ) := by
      dsimp [C, K]; rw [sunflowerConst_eq]; nlinarith
    have hd_le_base : (d : ℝ) ≤ C * Real.log (n : ℝ) := by
      have hC1 : 1 ≤ C := by dsimp [C, K]; rw [sunflowerConst_eq]; linarith
      nlinarith
    have hpow_le : (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d ≤
        (C * Real.log (n : ℝ)) ^ (d + 1) := by
      rw [pow_succ']
      exact mul_le_mul hd_le_base (pow_le_pow_left₀ hlog_base_pos.le hbase_le d)
        (by positivity) (by positivity)
    refine hpow_le.trans ?_
    have hCpow_pos : (0 : ℝ) < (C * Real.log (n : ℝ)) ^ ((d + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast, ← Real.exp_log hCpow_pos, Real.log_rpow (by positivity)]
    have hN₁_le : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hlog_C := hlogC n hN₁_le
    have hexp_le : ((d + 1 : ℕ) : ℝ) * Real.log (C * Real.log (n : ℝ)) ≤
        (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      have hd1_le :
          ((d + 1 : ℕ) : ℝ) ≤ (1 / 3 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
        have hratio : (12 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
          have he4 : (50 : ℝ) < Real.exp 4 := by
            have h1 : (2.7 : ℝ) < Real.exp 1 := by
              have hb := Real.exp_bound (x := 1) (n := 6) (by norm_num) (by norm_num)
              rw [abs_le] at hb
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
              norm_num at hb; linarith
            have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
              pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
            rw [← Real.exp_nat_mul] at h4
            norm_num at h4; linarith
          have hlogx : Real.log (Real.log (n : ℝ)) - 4 ≤ Real.log (n : ℝ) / Real.exp 4 - 1 := by
            have hdiv : Real.log (Real.log (n : ℝ) / Real.exp 4) ≤
                Real.log (n : ℝ) / Real.exp 4 - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (by linarith) (Real.exp_pos 4))
            rw [Real.log_div (by linarith) (Real.exp_pos 4).ne', Real.log_exp] at hdiv
            exact hdiv
          have hexp_ge : Real.exp 4 ≤ Real.log (n : ℝ) := by
            have hexp : Real.exp (Real.exp 4) < (n : ℝ) := by
              have h1 : Nat.ceil (Real.exp (Real.exp 4)) + 1 ≤ n :=
                le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
              have h2 : (Nat.ceil (Real.exp (Real.exp 4)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
              linarith [Nat.le_ceil (Real.exp (Real.exp 4))]
            have h1 := Real.log_lt_log (Real.exp_pos _) hexp
            rw [Real.log_exp] at h1
            exact h1.le
          have h12 : 12 * (Real.log (n : ℝ) / Real.exp 4) ≤ (12 / 50 : ℝ) * Real.log (n : ℝ) := by
            have h1 : Real.log (n : ℝ) / Real.exp 4 ≤ Real.log (n : ℝ) / 50 :=
              div_le_div_of_nonneg_left (by linarith) (by norm_num) he4.le
            linarith
          have h36 : (36 : ℝ) ≤ (38 / 50 : ℝ) * Real.log (n : ℝ) := by nlinarith
          linarith
        have h1 : (1 : ℝ) ≤ (1 / 12 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        push_cast
        have hadd : (1 / 4 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) +
            (1 / 12 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) =
            (1 / 3 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by ring
        linarith
      calc ((d + 1 : ℕ) : ℝ) * Real.log (C * Real.log (n : ℝ))
          ≤ ((1 / 3 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) *
              ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul hd1_le hlog_C (Real.log_nonneg hClog_gt.le) (by positivity)
        _ = (1 / 2 : ℝ) * Real.log (n : ℝ) := by
            field_simp [(by linarith : (0 : ℝ) < Real.log (Real.log (n : ℝ))).ne']
    calc Real.exp (((d + 1 : ℕ) : ℝ) * Real.log (C * Real.log (n : ℝ)))
        ≤ Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.2 hexp_le
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  -- Finish: `n^(1/2) / n + 1 / n ≤ 2 * n^(-1/2) ≤ n^(-1/4)` since `n ≥ 1600 ≥ 16`.
  have herr_le : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) + 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]; norm_num
    have h2 : 1 / (n : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have h3 : 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hroot : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow : (2 : ℝ) ^ (4 : ℝ) ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul hn_pos.le]; norm_num; linarith
        exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity)
          (by norm_num : (0 : ℝ) < 4)).1 hpow
      have hmul := mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)))
      rw [← Real.rpow_add hn_pos] at hmul
      norm_num at hmul
      exact hmul
    linarith
  have hdiv : (d : ℝ) * (8 * sunflowerConst * Real.log ((d : ℝ) / ε)) ^ d / (n : ℝ) ≤
      (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hnum_le hn_pos.le
  linarith

/-- **Theorem 1.3 (`thm:U1-main`, `random.tex:266`)**: There exist constants `τ > 0`, `c > 0`, and
`N₀ ≥ 1` such that for all `n ≥ N₀`, every sampler of decision depth at most
`τ * log n / log log n` produces a distribution at statistical distance at least `1 - n^(-c)` from
`U_1^n`. -/
theorem decisionDepth_sampling_U1_lower_bound :
    ∃ (τ c : ℝ) (N₀ : ℕ), 0 < τ ∧ 0 < c ∧
      ∀ (n : ℕ) (hn1 : 1 ≤ n), N₀ ≤ n →
        ∀ (m d : ℕ) (f : BitString m → BitString n),
          HasDecisionDepth d f →
          (d : ℝ) ≤ τ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
          1 - (n : ℝ) ^ (-c) ≤ dist (sampledDist f) (uniformSlice n 1 hn1) := by
  obtain ⟨τ, c, N₁, hτ, hc, hmain⟩ := dnf_sampling_U1_lower_bound 1 zero_lt_one
  refine ⟨min τ (1 / 2), c, max N₁ 16, lt_min hτ (by norm_num), hc,
    fun n hn1 hn m d f hdd hd => ?_⟩
  have hN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) < 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) this
  have hlogn : 2 < Real.log (n : ℝ) := by
    have h16 : (2 : ℝ) ^ 4 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn16
    have hlog := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hloglog : 1 < Real.log (Real.log (n : ℝ)) := by
    have hexp1_lt : Real.exp 1 < 2.75 := by
      have h := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
      rw [abs_le] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h; linarith
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
      have : Real.exp (0.69 : ℝ) < 2 := by
        have h := Real.exp_bound (x := (0.69 : ℝ)) (n := 5) (by norm_num) (by norm_num)
        rw [abs_le] at h
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h; linarith
      rw [← Real.log_exp (0.69 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) this
    have h16 : (2 : ℝ) ^ 4 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn16
    have hlog16 := Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hlog16
    push_cast at hlog16
    have he1 : Real.exp 1 < Real.log (n : ℝ) := by linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he1
  have hlog_div_nn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by positivity
  have hd_τ : (d : ℝ) ≤ τ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    hd.trans (by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hlog_div_nn)
  have hd_half : (d : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (d : ℝ) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      hd.trans (by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlog_div_nn)
    have h2 : (1 / 2 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤
        (1 / 2 : ℝ) * Real.log (n : ℝ) :=
      div_le_self (by positivity) hloglog.le
    linarith
  have h2d_le_n : ((2 ^ d : ℕ) : ℝ) ≤ 1 * (n : ℝ) ^ (1 : ℝ) := by
    rw [one_mul, Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ d), Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hexp : (d : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by nlinarith
    calc Real.exp ((d : ℝ) * Real.log 2) ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.2 hexp
      _ = (n : ℝ) := Real.exp_log hn_pos
  exact hmain n hn1 hN₁ m (2 ^ d) d f (HasDNFRep.of_hasDecisionDepth hdd) h2d_le_n hd_τ

end Papers.arxiv_2305_04363
