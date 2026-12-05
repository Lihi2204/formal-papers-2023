module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.MatchingRel
public import Papers.arxiv_2302_13116.Effectivity
public import Papers.arxiv_2302_13116.Straubing
public import Cslib.Computability.Languages.SyntacticMonoid
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability and Verification Languages (Section 5.3, Part 1)

This module formalizes the stability and verification-language infrastructure of Section 5.3 of
*"The $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages"* (Göller & Grosshans,
`arXiv:2302.13116`):

* Syntactic-monoid stability indices and quasi-aperiodicity transfer
  (`exists_stability_index`, `isRegular_and_quasiAperiodic_of_monoidHom`,
  `inFOPlus_of_quasiAperiodic_syntactic`).
* Horizontal and vertical evaluation alphabets (`EvalHorizAlpha`, `EvalVertAlpha`), verification
  languages $\mathcal{V}_{\varphi_L}, \mathcal{V}_{\psi_L}$ (`evalHorizVerifLang`,
  `evalVertVerifLang`), and evaluation languages $\mathcal{E}_{\varphi_L, r},
  \mathcal{E}_{\psi_L, e}$ (`evalHorizLang`, `evalVertLang`).
* Lemma `lem:Finite_Ext-algebra_morphisms_stability`: ultimate periodicity of length-slices of
  $\varphi_L$ and $\psi_L$ (`ext_morphism_stability`).
* Lemma `lemma quasi`: $\mathcal{V}_{\varphi_L}$ and $\mathcal{V}_{\psi_L}$ are regular languages
  with quasi-aperiodic syntactic morphisms (`evalHorizVerifLang_quasiAperiodic`,
  `evalVertVerifLang_quasiAperiodic`).

## Main definitions

* `EvalHorizAlpha`, `EvalVertAlpha`, `VerifMem`, `verifLang`
* `horizPadPred`, `vertPadPred`, `evalHorizVerifLang`, `evalVertVerifLang`
* `evalHorizHom`, `evalVertHom`, `evalHorizLang`, `evalVertLang`

## Main results

* `exists_stability_index`, `isRegular_and_quasiAperiodic_of_monoidHom`,
  `inFOPlus_of_quasiAperiodic_syntactic`
* `semilinearRep_ultimately_periodic_one`, `ext_morphism_stability`
* `verifLang_regular_and_quasiAperiodic`, `evalHorizVerifLang_quasiAperiodic`,
  `evalVertVerifLang_quasiAperiodic` (Lemma `lemma quasi`)
-/

public section

namespace Papers.arxiv_2302_13116

open Cslib.Language

/-! ### Syntactic monoids and quasi-aperiodicity transfer -/

/-- Setwise product on `Finset M` for stability index computations. -/
private def finsetMulEv {M : Type*} [Monoid M] [DecidableEq M] (A B : Finset M) : Finset M :=
  A.biUnion fun a => B.image (a * ·)

private theorem mem_finsetMulEv {M : Type*} [Monoid M] [DecidableEq M] {A B : Finset M} {x : M} :
    x ∈ finsetMulEv A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  simp [finsetMulEv]

@[ext]
private structure FinsetMonoidEv (M : Type*) where
  val : Finset M

private instance {M : Type*} [Monoid M] [DecidableEq M] : Monoid (FinsetMonoidEv M) where
  mul A B := ⟨finsetMulEv A.val B.val⟩
  one := ⟨{1}⟩
  mul_assoc A B C := by
    cases A; cases B; cases C; apply FinsetMonoidEv.ext; ext x
    change x ∈ finsetMulEv (finsetMulEv _ _) _ ↔ x ∈ finsetMulEv _ (finsetMulEv _ _)
    simp only [mem_finsetMulEv]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩
  one_mul A := by
    cases A; apply FinsetMonoidEv.ext; ext x
    change x ∈ finsetMulEv {1} _ ↔ _
    simp [mem_finsetMulEv]
  mul_one A := by
    cases A; apply FinsetMonoidEv.ext; ext x
    change x ∈ finsetMulEv _ {1} ↔ _
    simp [mem_finsetMulEv]

private instance {M : Type*} [Finite M] : Finite (FinsetMonoidEv M) :=
  Finite.of_injective FinsetMonoidEv.val fun a b h => by cases a; cases b; cases h; rfl

/-- Image of words of exact length `k` under `f : FreeMonoid α →* M` as a `FinsetMonoidEv M`. -/
private noncomputable def lenSliceFinset {α M : Type*} [Fintype α] [Monoid M] [DecidableEq M]
    (f : FreeMonoid α →* M) (k : ℕ) : FinsetMonoidEv M :=
  ⟨Finset.univ.image fun w : Fin k → α => f (FreeMonoid.ofList (List.ofFn w))⟩

private theorem mem_lenSliceFinset {α M : Type*} [Fintype α] [Monoid M] [DecidableEq M]
    (f : FreeMonoid α →* M) (k : ℕ) (m : M) :
    m ∈ (lenSliceFinset f k).val ↔ ∃ w : List α, w.length = k ∧ f (FreeMonoid.ofList w) = m := by
  simp only [lenSliceFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨List.ofFn w, List.length_ofFn, rfl⟩
  · rintro ⟨w, hlen, rfl⟩
    refine ⟨fun i : Fin k => w[i.val]'(by omega), ?_⟩
    exact congrArg (fun l => f (FreeMonoid.ofList l))
      (List.ext_getElem (by simp [hlen]) fun i _ _ => by simp)

private theorem lenSliceFinset_pow {α M : Type*} [Fintype α] [Monoid M] [DecidableEq M]
    (f : FreeMonoid α →* M) (k r : ℕ) :
    (lenSliceFinset f k) ^ r = lenSliceFinset f (r * k) := by
  induction r with
  | zero =>
    apply FinsetMonoidEv.ext; ext m
    simp only [pow_zero, zero_mul, mem_lenSliceFinset]
    change m ∈ ({1} : Finset M) ↔ _
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], rfl, map_one f⟩
    · rintro ⟨w, hw, rfl⟩; rw [List.length_eq_zero_iff.mp hw]; exact map_one f
  | succ r ih =>
    rw [pow_succ, ih, Nat.succ_mul]
    apply FinsetMonoidEv.ext; ext m
    change m ∈ finsetMulEv (lenSliceFinset f (r * k)).val (lenSliceFinset f k).val ↔
      m ∈ (lenSliceFinset f (r * k + k)).val
    simp only [mem_finsetMulEv, mem_lenSliceFinset]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u ++ v, by simp [hu, hv], by rw [FreeMonoid.ofList_append, map_mul]⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨f (FreeMonoid.ofList (w.take (r * k))), ⟨w.take (r * k), by simp; omega, rfl⟩,
        f (FreeMonoid.ofList (w.drop (r * k))), ⟨w.drop (r * k), by simp; omega, rfl⟩, ?_⟩
      rw [← map_mul, ← FreeMonoid.ofList_append, List.take_append_drop]

/-- Every morphism `f : FreeMonoid α →* M` into a finite monoid has a positive stability index
`s > 0` such that `f(α^s) = f(α^(q * s))` for all `q ≥ 1`. -/
theorem exists_stability_index {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (f : FreeMonoid α →* M) :
    ∃ s : ℕ, 0 < s ∧ ∀ q : ℕ, 0 < q →
      { m : M | ∃ w : List α, w.length = q * s ∧ f (FreeMonoid.ofList w) = m } =
      { m : M | ∃ w : List α, w.length = s ∧ f (FreeMonoid.ofList w) = m } := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hspos, hidem⟩ := exists_spow_idempotent (lenSliceFinset f 1)
  have hpow : ∀ q : ℕ, 0 < q → (lenSliceFinset f 1) ^ (q * s) = (lenSliceFinset f 1) ^ s := by
    have hsp : spow (lenSliceFinset f 1) (s - 1) = (lenSliceFinset f 1) ^ s := by
      rw [spow_eq_pow_succ, Nat.sub_add_cancel hspos]
    rw [hsp] at hidem
    intro q hq
    induction q with
    | zero => omega
    | succ q ih =>
      cases q with
      | zero => simp
      | succ q =>
        rw [show (q + 2) * s = (q + 1) * s + s by ring, pow_add, ih (Nat.succ_pos q), hidem]
  refine ⟨s, hspos, fun q hq => ?_⟩
  ext m
  have h1 := hpow q hq
  rw [lenSliceFinset_pow, lenSliceFinset_pow, mul_one, mul_one] at h1
  have hm : m ∈ (lenSliceFinset f (q * s)).val ↔ m ∈ (lenSliceFinset f s).val := by rw [h1]
  rw [mem_lenSliceFinset, mem_lenSliceFinset] at hm
  exact hm

/-- If a language `L` over a finite alphabet is recognized by a quasi-aperiodic morphism into a
finite monoid, then `L` is regular and its syntactic morphism `L.homSyntacticMonoid` is
quasi-aperiodic. -/
theorem isRegular_and_quasiAperiodic_of_monoidHom {α M : Type} [Finite α] [Monoid M] [Finite M]
    {L : Language α} (f : FreeMonoid α →* M) (hqa : IsQuasiAperiodicMonoidHom f)
    (s : Set M) (hrec : ∀ w : List α, w ∈ L ↔ f (FreeMonoid.ofList w) ∈ s) :
    L.IsRegular ∧ IsQuasiAperiodicMonoidHom L.homSyntacticMonoid := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hreg : L.IsRegular := by
    have heq : (f ∘ FreeMonoid.ofList) ⁻¹' s = L := by ext w; exact (hrec w).symm
    rw [← heq]; exact Language.IsRegular.of_finite_monoid f s
  refine ⟨hreg, ?_⟩
  intro k S hSsub hS
  have ⟨e, heS, _, hid, _⟩ := hS
  have he_mem : e ∈ { m : L.SyntacticMonoid |
      ∃ w : List α, w.length = k ∧ L.homSyntacticMonoid (FreeMonoid.ofList w) = m } :=
    hSsub heS
  obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := he_mem
  obtain ⟨r, hrpos, hidem⟩ := exists_spow_idempotent (lenSliceFinset f k)
  have hsp : spow (lenSliceFinset f k) (r - 1) = (lenSliceFinset f k) ^ r := by
    rw [spow_eq_pow_succ, Nat.sub_add_cancel hrpos]
  rw [hsp] at hidem
  have hslice_eq : ∀ i : ℕ, 0 < i →
      (lenSliceFinset f k) ^ (i * r) = (lenSliceFinset f k) ^ r := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      cases i with
      | zero => simp
      | succ i =>
        rw [show (i + 2) * r = (i + 1) * r + r by ring, pow_add, ih (Nat.succ_pos i), hidem]
  intro x hx y hy
  suffices h1 : ∀ z : LocalGroup hS, z = 1 from
    congrArg LocalGroup.val ((h1 ⟨x, hx⟩).trans (h1 ⟨y, hy⟩).symm)
  intro z
  obtain ⟨w₁, hw₁_len, hw₁_eq⟩ := hSsub z.mem
  let w : List α := listPow w₀ (r - 1) ++ w₁
  have hw_len : w.length = r * k := by
    simp only [w, List.length_append, listPow_length, hw₀_len, hw₁_len]
    cases r with | zero => omega | succ r' => simp [Nat.succ_mul]
  have hw_syn : L.homSyntacticMonoid (FreeMonoid.ofList w) = z.val := by
    have hlp : ∀ n : ℕ, L.homSyntacticMonoid (FreeMonoid.ofList (listPow w₀ n)) = e ^ n := by
      intro n
      induction n with
      | zero => simp [listPow_zero]
      | succ n ih =>
        rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hw₀_eq, ih, pow_succ']
    rw [show w = listPow w₀ (r - 1) ++ w₁ from rfl, FreeMonoid.ofList_append, map_mul,
      hlp, hw₁_eq]
    have he_pow : ∀ n : ℕ, e ^ n * z.val = z.val := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, ih, (hid z.val z.mem).1]
    exact he_pow (r - 1)
  let m : M := f (FreeMonoid.ofList w)
  have hm_pow_mem : ∀ i : ℕ, 0 < i →
      m ^ i ∈ { x : M | ∃ u : List α, u.length = r * k ∧ f (FreeMonoid.ofList u) = x } := by
    intro i hi
    have h1 : m ^ i ∈ ((lenSliceFinset f k) ^ (i * r)).val := by
      rw [lenSliceFinset_pow, mem_lenSliceFinset]
      refine ⟨listPow w i, by rw [listPow_length, hw_len]; ring, ?_⟩
      induction i with
      | zero => omega
      | succ i' ih' =>
        cases i' with
        | zero => simp [listPow_one, m]
        | succ i'' =>
          rw [listPow_succ, FreeMonoid.ofList_append, map_mul, ih' (Nat.succ_pos i''),
            ← pow_succ']
    rw [hslice_eq i hi, lenSliceFinset_pow, mem_lenSliceFinset] at h1
    exact h1
  obtain ⟨ω, hωpos, hωidem⟩ := exists_idempotent_pow M
  let G : Set M := { x | ∃ j : ℕ, m ^ (ω + j) = x }
  have hG_sub : G ⊆ { x : M | ∃ u : List α, u.length = r * k ∧ f (FreeMonoid.ofList u) = x } := by
    rintro _ ⟨j, rfl⟩; exact hm_pow_mem (ω + j) (by omega)
  have hG_grp : IsGroupSubset G := by
    have hmul_ω : ∀ n : ℕ, 0 < n → m ^ (n * ω) = m ^ ω := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [show (n + 2) * ω = (n + 1) * ω + ω by ring, pow_add, ih (Nat.succ_pos n), hωidem m]
    refine ⟨m ^ ω, ⟨0, by simp⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨ω + a + b, by rw [← pow_add]; congr 1; omega⟩
    · rintro _ ⟨a, rfl⟩
      constructor
      · rw [← pow_add, show ω + (ω + a) = (ω + ω) + a by omega, pow_add, pow_add, hωidem m,
          ← pow_add]
      · rw [← pow_add, show ω + a + ω = ω + ω + a by omega, pow_add, pow_add, hωidem m, ← pow_add]
    · rintro _ ⟨a, rfl⟩
      let b := (a + 1) * ω - a
      have ha_le : a ≤ (a + 1) * ω := by nlinarith
      have h3 : (a + 3) * ω = ω + (ω + (a + 1) * ω) := by ring
      refine ⟨m ^ (ω + b), ⟨b, rfl⟩, ?_, ?_⟩
      · rw [← pow_add, show ω + a + (ω + b) = (a + 3) * ω by dsimp only [b]; omega]
        exact hmul_ω (a + 3) (by omega)
      · rw [← pow_add, show ω + b + (ω + a) = (a + 3) * ω by dsimp only [b]; omega]
        exact hmul_ω (a + 3) (by omega)
  have hG_triv := hqa (r * k) G hG_sub hG_grp
  have hm_eq : m ^ ω = m ^ (ω + 1) := hG_triv ⟨0, by simp⟩ ⟨1, rfl⟩
  have hsyn_eq : L.homSyntacticMonoid (FreeMonoid.ofList (listPow w ω)) =
      L.homSyntacticMonoid (FreeMonoid.ofList (listPow w (ω + 1))) := by
    rw [Language.homSyntacticMonoid_iff_myhillCongruence]
    intro u v
    have hfm : ∀ n : ℕ, f (FreeMonoid.ofList (listPow w n)) = m ^ n := by
      intro n
      induction n with
      | zero => simp [listPow_zero]
      | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, ih, pow_succ']
    rw [hrec, hrec, FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul,
      FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul, hfm, hfm, hm_eq]
  have hpow_syn : ∀ n : ℕ, L.homSyntacticMonoid (FreeMonoid.ofList (listPow w n)) = z.val ^ n := by
    intro n
    induction n with
    | zero => simp [listPow_zero]
    | succ n ih => rw [listPow_succ, FreeMonoid.ofList_append, map_mul, hw_syn, ih, pow_succ']
  rw [hpow_syn, hpow_syn] at hsyn_eq
  have hz_pow : ∀ n : ℕ, 0 < n → (z ^ n).val = z.val ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ z (n + 1), pow_succ z.val (n + 1)]
        change (z ^ (n + 1)).val * z.val = _
        rw [ih (Nat.succ_pos n)]
  have hz_eq : z ^ ω = z ^ (ω + 1) :=
    LocalGroup.ext (by rw [hz_pow ω hωpos, hz_pow (ω + 1) (by omega), hsyn_eq])
  rw [pow_succ] at hz_eq
  exact mul_left_cancel (hz_eq.symm.trans (mul_one _).symm)

/-- Every regular language with quasi-aperiodic syntactic morphism is definable in
$\mathrm{FO}[+]$ (via Straubing's theorem). -/
theorem inFOPlus_of_quasiAperiodic_syntactic {α : Type} [Finite α] {L : Language α}
    (hreg : L.IsRegular) (hqa : IsQuasiAperiodicMonoidHom L.homSyntacticMonoid) :
    WordFOFormula.InFOPlus L := by
  have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).mp hreg
  have hrec : ({ w : List α | L.homSyntacticMonoid (FreeMonoid.ofList w) ∈
      (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L } : Language α) = L := by
    ext w
    change (∃ y ∈ L, L.homSyntacticMonoid (FreeMonoid.ofList y) =
      L.homSyntacticMonoid (FreeMonoid.ofList w)) ↔ w ∈ L
    constructor
    · rintro ⟨y, hy, heq⟩
      have h := Language.homSyntacticMonoid_iff_myhillCongruence.mp heq [] []
      have hy' : [] ++ y ++ [] ∈ L := by simpa using hy
      simpa using h.mp hy'
    · intro hw; exact ⟨w, hw, rfl⟩
  rw [← hrec]
  exact quasiAperiodic_monoid_isFOPlus L.homSyntacticMonoid hqa _

/-! ### Horizontal and vertical evaluation alphabets and languages -/

/-- Horizontal evaluation alphabet $\Gamma_{\varphi_L} = \varphi_L(\Sigma^\triangle \setminus
\{\varepsilon\}) \cup \{\$\}$, where `none` represents `\$` and `some r` represents a non-empty
horizontal image `r` (`longversion.tex:3740`). -/
abbrev EvalHorizAlpha {α : Type*} (V : VPAlphabet α) (L : Language α) :=
  Option { r : SyntacticR V L //
    ∃ w : WellMatchedWord V, w.val ≠ [] ∧ (syntacticHom V L).toFunR w = r }

/-- Vertical evaluation alphabet $\Gamma_{\psi_L} = \psi_L(\mathrm{Ext}(\Sigma^\triangle)_\uparrow)
\cup \{\$\}$, where `none` represents `\$` and `some f` represents a positive-height vertical image
`f` (`longversion.tex:3743`). -/
abbrev EvalVertAlpha {α : Type*} (V : VPAlphabet α) (L : Language α) :=
  Option { f : (syntacticExtAlgebra V L).O //
    ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = f }

/-- Inductive verification language for a padded alphabet `Option β` with padding predicate
`P : ℕ → β → Prop`: concatenations of blocks `$^k b` where `P k b` holds. -/
inductive VerifMem {β : Type*} (P : ℕ → β → Prop) : List (Option β) → Prop
  | nil : VerifMem P []
  | cons (k : ℕ) (b : β) {rest : List (Option β)} :
      P k b → VerifMem P rest → VerifMem P (List.replicate k none ++ [some b] ++ rest)

/-- Language of valid padded sequences for `P`. -/
@[expose] def verifLang {β : Type*} (P : ℕ → β → Prop) : Language (Option β) :=
  { w | VerifMem P w }

theorem mem_verifLang_iff {β : Type*} {P : ℕ → β → Prop} {w : List (Option β)} :
    w ∈ verifLang P ↔ VerifMem P w := Iff.rfl

theorem VerifMem.append {β : Type*} {P : ℕ → β → Prop} {u v : List (Option β)}
    (hu : VerifMem P u) (hv : VerifMem P v) : VerifMem P (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | cons k b hP _ ih =>
    simpa [List.append_assoc] using VerifMem.cons k b hP ih

/-- Horizontal padding predicate: `r` is the image of some well-matched word of length `k + 1`. -/
@[expose] def horizPadPred {α : Type*} (V : VPAlphabet α) (L : Language α) (k : ℕ)
    (s : { r : SyntacticR V L //
      ∃ w : WellMatchedWord V, w.val ≠ [] ∧ (syntacticHom V L).toFunR w = r }) : Prop :=
  ∃ w : WellMatchedWord V, w.val.length = k + 1 ∧ (syntacticHom V L).toFunR w = s.1

/-- Vertical padding predicate: `f` is the image of some context `(u, v)` with `|u| = k + 1` and
`Δ(u) > 0`. -/
@[expose] def vertPadPred {α : Type*} (V : VPAlphabet α) (L : Language α) (k : ℕ)
    (f : { e : (syntacticExtAlgebra V L).O //
      ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = e }) : Prop :=
  ∃ c : Context V, c.left.length = k + 1 ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = f.1

/-- Horizontal verification language $\mathcal{V}_{\varphi_L}$ (`longversion.tex:3748`). -/
@[expose] def evalHorizVerifLang {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Language (EvalHorizAlpha V L) :=
  verifLang (horizPadPred V L)

/-- Vertical verification language $\mathcal{V}_{\psi_L}$ (`longversion.tex:3750`). -/
@[expose] def evalVertVerifLang {α : Type*} (V : VPAlphabet α) (L : Language α) :
    Language (EvalVertAlpha V L) :=
  verifLang (vertPadPred V L)

theorem mem_evalVertVerifLang_iff {α : Type*} {V : VPAlphabet α} {L : Language α}
    {w : List (EvalVertAlpha V L)} :
    w ∈ evalVertVerifLang V L ↔ VerifMem (vertPadPred V L) w := Iff.rfl

/-- Horizontal evaluation morphism $\mathrm{eval}_{\varphi_L} : \Gamma_{\varphi_L}^* \to R_L$
(`longversion.tex:3758`). -/
def evalHorizHom {α : Type*} (V : VPAlphabet α) (L : Language α) :
    FreeMonoid (EvalHorizAlpha V L) →* SyntacticR V L :=
  FreeMonoid.lift fun x => match x with | none => 1 | some s => s.1

/-- Vertical evaluation morphism $\mathrm{eval}_{\psi_L} : \Gamma_{\psi_L}^* \to O_L$
(`longversion.tex:3763`). -/
def evalVertHom {α : Type*} (V : VPAlphabet α) (L : Language α) :
    FreeMonoid (EvalVertAlpha V L) →* (syntacticExtAlgebra V L).O :=
  FreeMonoid.lift fun x => match x with | none => 1 | some f => f.1

theorem evalHorizHom_replicate_none {α : Type*} (V : VPAlphabet α) (L : Language α) (k : ℕ) :
    evalHorizHom V L (FreeMonoid.ofList (List.replicate k none)) = 1 := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, ih, mul_one]
    simp [evalHorizHom]

theorem evalVertHom_replicate_none {α : Type*} (V : VPAlphabet α) (L : Language α) (k : ℕ) :
    evalVertHom V L (FreeMonoid.ofList (List.replicate k none)) = 1 := by
  induction k with
  | zero => exact map_one _
  | succ k ih =>
    rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul, ih, mul_one]
    simp [evalVertHom]

theorem evalHorizHom_of {α : Type*} (V : VPAlphabet α) (L : Language α)
    (x : EvalHorizAlpha V L) :
    evalHorizHom V L (FreeMonoid.of x) = match x with | none => 1 | some s => s.1 :=
  FreeMonoid.lift_eval_of _ x

theorem evalVertHom_of {α : Type*} (V : VPAlphabet α) (L : Language α)
    (x : EvalVertAlpha V L) :
    evalVertHom V L (FreeMonoid.of x) = match x with | none => 1 | some f => f.1 :=
  FreeMonoid.lift_eval_of _ x

/-- Horizontal evaluation language $\mathcal{E}_{\varphi_L, r} = \mathcal{V}_{\varphi_L} \cap
\mathrm{eval}_{\varphi_L}^{-1}(r)$ (`longversion.tex:3769`). -/
@[expose] def evalHorizLang {α : Type*} (V : VPAlphabet α) (L : Language α)
    (r : SyntacticR V L) : Language (EvalHorizAlpha V L) :=
  evalHorizVerifLang V L ⊓ { w | evalHorizHom V L (FreeMonoid.ofList w) = r }

/-- Vertical evaluation language $\mathcal{E}_{\psi_L, e} = \mathcal{V}_{\psi_L} \cap
\mathrm{eval}_{\psi_L}^{-1}(e)$ (`longversion.tex:3774`). -/
@[expose] def evalVertLang {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Language (EvalVertAlpha V L) :=
  evalVertVerifLang V L ⊓ { w | evalVertHom V L (FreeMonoid.ofList w) = e }

/-! ### Lemma `lem:Finite_Ext-algebra_morphisms_stability` -/

/-- Helper: combine finitely many ultimately periodic predicates into a single `(t, p)` with
`1 ≤ t` and `0 < p`. -/
private theorem combine_ultimately_periodic {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ x : ι, ∃ k : ℕ, ∃ p > 0, ∀ n ≥ k, P x n ↔ P x (n + p)) :
    ∃ t : ℕ, ∃ p : ℕ, 1 ≤ t ∧ 0 < p ∧
      ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p → ∀ x : ι, P x i ↔ P x j := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose k p hp hper using h
  let t : ℕ := max 1 (Finset.univ.sup k)
  let Pprod : ℕ := ∏ x : ι, p x
  have hPpos : 0 < Pprod := Finset.prod_pos fun x _ => hp x
  have hstep : ∀ x : ι, ∀ n ≥ t, P x n ↔ P x (n + Pprod) := by
    intro x n hn
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ x)
    have hkx : k x ≤ n := (Finset.le_sup (Finset.mem_univ x)).trans ((le_max_right 1 _).trans hn)
    have hmul : ∀ m : ℕ, P x n ↔ P x (n + m * p x) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact ih.trans (hper x (n + m * p x) (by omega))
    have hPeq : q * p x = Pprod := by rw [Nat.mul_comm, ← hq]
    simpa [hPeq] using hmul q
  have hmulP : ∀ (x : ι) (n m : ℕ), t ≤ n → (P x n ↔ P x (n + m * Pprod)) := by
    intro x n m hn
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hstep x (n + m * Pprod) (by omega))
  refine ⟨t, Pprod, le_max_left 1 _, hPpos, fun i j hi hj hmod x => ?_⟩
  wlog hle : i ≤ j generalizing i j
  · exact (this j i hj hi hmod.symm (le_of_not_ge hle)).symm
  have hdvd : Pprod ∣ j - i := by
    have h1 := Nat.div_add_mod i Pprod
    have h2 := Nat.div_add_mod j Pprod
    refine ⟨j / Pprod - i / Pprod, ?_⟩
    have hdiv : i / Pprod ≤ j / Pprod := Nat.div_le_div_right hle
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hj_eq : j = i + m * Pprod := by rw [Nat.mul_comm]; omega
  rw [hj_eq]
  exact hmulP x i m hi

/-- Incrementing one coefficient in `linearComb` adds the corresponding period vector. -/
private theorem linearComb_set_succ {d : ℕ} :
    ∀ (ps : List (Fin d → ℕ)) (cs : List ℕ) (idx : ℕ) (hlen : cs.length = ps.length)
      (hidx : idx < ps.length) (j : Fin d),
      linearComb ps (cs.set idx (cs[idx]'(hlen ▸ hidx) + 1)) j =
        linearComb ps cs j + ps[idx] j
  | [], _, _, _, hidx, _ => absurd hidx (Nat.not_lt_zero _)
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | p :: ps, c :: cs, 0, _, _, j => by
    simp only [List.set_cons_zero, List.getElem_cons_zero, linearComb]
    ring
  | p :: ps, c :: cs, idx + 1, hlen, hidx, j => by
    simp only [List.set_cons_succ, List.getElem_cons_succ, linearComb]
    have ih := linearComb_set_succ ps cs idx (by simpa using hlen) (by simpa using hidx) j
    rw [ih]; omega

/-- Every 1-dimensional linear set is ultimately periodic. -/
private theorem linearRep_ultimately_periodic_one (L : LinearRep 1) :
    ∃ k p : ℕ, 0 < p ∧ ∀ n ≥ k,
      (fun _ : Fin 1 => n) ∈ L.toSet ↔ (fun _ : Fin 1 => n + p) ∈ L.toSet := by
  classical
  by_cases hex : ∃ v ∈ L.periods, 0 < v 0
  · obtain ⟨v, hv_mem, hv_pos⟩ := hex
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hv_mem
    let P : ℕ := L.periods[idx] 0
    have hPpos : 0 < P := hv_pos
    have hadd : ∀ n : ℕ, (fun _ : Fin 1 => n) ∈ L.toSet → (fun _ : Fin 1 => n + P) ∈ L.toSet := by
      rintro n ⟨cs, hlen, hfun⟩
      refine ⟨cs.set idx (cs[idx]'(hlen ▸ hidx) + 1), by simp [hlen], ?_⟩
      ext j
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have h0 := congrFun hfun 0
      rw [linearComb_set_succ L.periods cs idx hlen hidx 0]
      omega
    have hadd_mul : ∀ m n : ℕ, (fun _ : Fin 1 => n) ∈ L.toSet →
        (fun _ : Fin 1 => n + m * P) ∈ L.toSet := by
      intro m
      induction m with
      | zero => intro n hn; simpa using hn
      | succ m ih =>
        intro n hn
        have := hadd (n + m * P) (ih n hn)
        simpa [Nat.succ_mul, Nat.add_assoc] using this
    let rep : Fin P → ℕ := fun r =>
      if h : ∃ m : ℕ, m % P = r.val ∧ (fun _ : Fin 1 => m) ∈ L.toSet then Nat.find h else 0
    let K : ℕ := Finset.univ.sup rep
    refine ⟨K, P, hPpos, fun n hn => ⟨hadd n, fun hnp => ?_⟩⟩
    let r : Fin P := ⟨n % P, Nat.mod_lt n hPpos⟩
    have hexr : ∃ m : ℕ, m % P = r.val ∧ (fun _ : Fin 1 => m) ∈ L.toSet :=
      ⟨n + P, by simp [r], hnp⟩
    have hm_spec := Nat.find_spec hexr
    have hm_le : Nat.find hexr ≤ n := by
      have h1 : Nat.find hexr = rep r := by simp [rep, hexr]
      exact h1 ▸ (Finset.le_sup (Finset.mem_univ r)).trans hn
    have hdiff : n = Nat.find hexr + ((n - Nat.find hexr) / P) * P := by
      have hmod : (n - Nat.find hexr) % P = 0 := by
        have h1 := Nat.div_add_mod n P
        have h2 := Nat.div_add_mod (Nat.find hexr) P
        have h3 : n % P = Nat.find hexr % P := hm_spec.1.symm
        have hdiv : Nat.find hexr / P ≤ n / P := Nat.div_le_div_right hm_le
        have hsub : n - Nat.find hexr = P * (n / P - Nat.find hexr / P) := by
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hsub, Nat.mul_mod_right]
      have h4 := Nat.div_add_mod (n - Nat.find hexr) P
      rw [hmod, add_zero, Nat.mul_comm] at h4
      omega
    rw [hdiff]
    exact hadd_mul _ _ hm_spec.2
  · push Not at hex
    have hzero : ∀ (ps : List (Fin 1 → ℕ)) (cs : List ℕ),
        (∀ v ∈ ps, v 0 = 0) → linearComb ps cs 0 = 0 := by
      intro ps cs hps
      induction ps generalizing cs with
      | nil => rfl
      | cons p ps ih =>
        cases cs with
        | nil => rfl
        | cons c cs =>
          simp only [linearComb_cons,
            hps p List.mem_cons_self, mul_zero, zero_add]
          exact ih cs fun v hv => hps v (List.mem_cons_of_mem _ hv)
    refine ⟨L.base 0 + 1, 1, Nat.one_pos, fun n hn => ?_⟩
    have hnot : ∀ m : ℕ, L.base 0 < m → (fun _ : Fin 1 => m) ∉ L.toSet := by
      rintro m hm ⟨cs, _, hfun⟩
      have h0 := congrFun hfun 0
      rw [hzero L.periods cs (fun v hv => Nat.eq_zero_of_le_zero (hex v hv)), add_zero] at h0
      omega
    exact iff_of_false (hnot n (by omega)) (hnot (n + 1) (by omega))

/-- Every 1-dimensional semilinear set is ultimately periodic. -/
theorem semilinearRep_ultimately_periodic_one (S : SemilinearRep 1) :
    ∃ k p : ℕ, 0 < p ∧ ∀ n ≥ k,
      (fun _ : Fin 1 => n) ∈ S.toSet ↔ (fun _ : Fin 1 => n + p) ∈ S.toSet := by
  obtain ⟨t, p, _, hp, hper⟩ := combine_ultimately_periodic
    (fun (i : Fin S.length) (n : ℕ) => (fun _ : Fin 1 => n) ∈ S[i.val].toSet)
    (fun i => linearRep_ultimately_periodic_one S[i.val])
  refine ⟨t, p, hp, fun n hn => ?_⟩
  have hmod : n % p = (n + p) % p := by rw [Nat.add_mod_right]
  constructor
  · rintro ⟨L, hL, hmem⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    exact ⟨S[i], hL, (hper n (n + p) hn (by omega) hmod ⟨i, hi⟩).mp hmem⟩
  · rintro ⟨L, hL, hmem⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    exact ⟨S[i], hL, (hper n (n + p) hn (by omega) hmod ⟨i, hi⟩).mpr hmem⟩

/-- Project a 2-dimensional semilinear presentation onto one coordinate (`0` or `1`). -/
private def projectSemilinear2 (S : SemilinearRep 2) (coord : Fin 2) : SemilinearRep 1 :=
  S.map fun L => ⟨fun _ => L.base coord, L.periods.map fun p (_ : Fin 1) => p coord⟩

private theorem linearComb_map_coord (coord : Fin 2) :
    ∀ (ps : List (Fin 2 → ℕ)) (cs : List ℕ),
      linearComb (ps.map fun p (_ : Fin 1) => p coord) cs (0 : Fin 1) = linearComb ps cs coord
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, c :: cs => by simp [linearComb, linearComb_map_coord coord ps cs]

private theorem mem_projectSemilinear2 (S : SemilinearRep 2) (coord : Fin 2) (n : ℕ) :
    (fun _ : Fin 1 => n) ∈ (projectSemilinear2 S coord).toSet ↔
      ∃ p ∈ S.toSet, p coord = n := by
  constructor
  · rintro ⟨L', hL', cs, hcs, hfun⟩
    obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hL'
    simp only [List.length_map] at hcs
    refine ⟨fun j => L.base j + linearComb L.periods cs j, ⟨L, hL, cs, hcs, rfl⟩, ?_⟩
    have h0 := congrFun hfun 0
    rw [linearComb_map_coord] at h0
    exact h0.symm
  · rintro ⟨p, ⟨L, hL, cs, hcs, rfl⟩, hcoord⟩
    refine ⟨⟨fun _ => L.base coord, L.periods.map fun q (_ : Fin 1) => q coord⟩,
      List.mem_map_of_mem hL, cs, by simp [hcs], ?_⟩
    ext j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    dsimp only
    rw [linearComb_map_coord, ← hcoord]

/-- Extract left and right lengths from an equality of marked split words `u # v = u' # v'`. -/
private theorem marked_split_length_eq {α : Type*} {u v u' v' : List α}
    (hceq : u.map some ++ [none] ++ v.map some = u'.map some ++ [none] ++ v'.map some) :
    u.length = u'.length ∧ v.length = v'.length := by
  have hlen_u : u.length = u'.length := by
    by_contra hne
    wlog hlt : u.length < u'.length generalizing u v u' v'
    · exact this hceq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hget := congrArg (fun l => l[u.length]?) hceq
    have hl : (u.map some ++ [none] ++ v.map some)[u.length]? = some none := by
      rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp
    have hr : (u'.map some ++ [none] ++ v'.map some)[u.length]? = some (some u'[u.length]) := by
      rw [List.append_assoc, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
        List.getElem?_eq_getElem hlt]; rfl
    rw [hl, hr] at hget; cases hget
  have hlen_v : v.length = v'.length := by
    have := congrArg List.length hceq
    simp only [List.length_append, List.length_map, List.length_singleton] at this
    omega
  exact ⟨hlen_u, hlen_v⟩

/-- Construct a `FinEnum` instance from `[Finite α]` via `Classical.choice`. -/
@[instance_reducible]
private noncomputable def finEnumOfFinite (α : Type) [Finite α] : FinEnum α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact FinEnum.ofList Finset.univ.toList (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))

/-- **Lemma `lem:Finite_Ext-algebra_morphisms_stability`** (`longversion.tex:3865`): for any VPL
`L` over a finite alphabet, the length-slices of $\varphi_L$, left-length slices of $\psi_L$ on
$\Delta > 0$, and right-length slices of $\psi_L$ on $\Delta > 0$ are all ultimately periodic. -/
theorem ext_morphism_stability {α : Type} [Finite α] {V : VPAlphabet α} {L : Language α}
    (hLwm : ∀ w ∈ L, WellMatched V w) (hfin : Finite (SyntacticR V L)) :
    (∃ t p : ℕ, 1 ≤ t ∧ 0 < p ∧ ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p →
      { r : SyntacticR V L | ∃ w : WellMatchedWord V,
          w.val.length = i ∧ (syntacticHom V L).toFunR w = r } =
      { r : SyntacticR V L | ∃ w : WellMatchedWord V,
          w.val.length = j ∧ (syntacticHom V L).toFunR w = r }) ∧
    (∃ t p : ℕ, 1 ≤ t ∧ 0 < p ∧ ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p →
      { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
          c.left.length = i ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e } =
      { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
          c.left.length = j ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e }) ∧
    (∃ t p : ℕ, 1 ≤ t ∧ 0 < p ∧ ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p →
      { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
          c.right.length = i ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e } =
      { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
          c.right.length = j ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e }) := by
  classical
  have _ := hLwm
  let feα : FinEnum α := finEnumOfFinite α
  let feR : FinEnum (SyntacticR V L) := finEnumOfFinite (SyntacticR V L)
  have hfinEnd : Finite (Function.End (SyntacticR V L)) :=
    inferInstanceAs (Finite (SyntacticR V L → SyntacticR V L))
  have hfinO : Finite (syntacticExtAlgebra V L).O := Subtype.finite
  let feO : FinEnum (syntacticExtAlgebra V L).O := finEnumOfFinite (syntacticExtAlgebra V L).O
  have h1 : ∃ t p : ℕ, 1 ≤ t ∧ 0 < p ∧ ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p →
      ∀ r : SyntacticR V L,
        (∃ w : WellMatchedWord V, w.val.length = i ∧ (syntacticHom V L).toFunR w = r) ↔
        (∃ w : WellMatchedWord V, w.val.length = j ∧ (syntacticHom V L).toFunR w = r) := by
    refine combine_ultimately_periodic
      (fun r n => ∃ w : WellMatchedWord V, w.val.length = n ∧ (syntacticHom V L).toFunR w = r)
      fun r => ?_
    let A := extAlgebraToDVPA (syntacticHom V L) (fun x => decide (x = r))
    let feΓ : FinEnum (Option (SyntacticR V L × α)) :=
      @finEnumOption (SyntacticR V L × α) (@FinEnum.prod (SyntacticR V L) α feR feα)
    let wt : α → Fin 1 → ℕ := fun _ _ => 1
    have hwt : ∀ w : List α, wordWeight wt w = fun _ => w.length := fun w => by
      induction w with
      | nil => ext j; simp
      | cons a t ih => ext j; simp [wordWeight_cons, ih, wt]; omega
    let S := @dvpaParikhRep α (SyntacticR V L) (Option (SyntacticR V L × α))
      feα feR feΓ _ _ V 1 A wt
    obtain ⟨k, p, hp, hper⟩ := semilinearRep_ultimately_periodic_one S
    have hspec := @dvpaParikhRep_spec α (SyntacticR V L) (Option (SyntacticR V L × α))
      feα feR _ feΓ _ V 1 A wt
    have hmem : ∀ n : ℕ, (fun _ : Fin 1 => n) ∈ S.toSet ↔
        ∃ w : WellMatchedWord V, w.val.length = n ∧ (syntacticHom V L).toFunR w = r := by
      intro n
      dsimp only [S]
      rw [hspec]
      change (∃ w ∈ A.language, wordWeight wt w = fun _ => n) ↔ _
      constructor
      · rintro ⟨w, hwA, hwn⟩
        rw [extAlgebraToDVPA_language] at hwA
        obtain ⟨hwm, hfr⟩ := hwA
        simp only [decide_eq_true_eq] at hfr
        refine ⟨⟨w, hwm⟩, ?_, hfr⟩
        exact congrFun (hwt w ▸ hwn) 0
      · rintro ⟨w, hlen, hfr⟩
        refine ⟨w.val,
          (extAlgebraToDVPA_language (syntacticHom V L) _).symm ▸ ⟨w.prop, by simp [hfr]⟩, ?_⟩
        rw [hwt, hlen]
    exact ⟨k, p, hp, fun n hn => by rw [← hmem n, ← hmem (n + p)]; exact hper n hn⟩
  have h23 : ∀ coord : Fin 2,
      ∃ t p : ℕ, 1 ≤ t ∧ 0 < p ∧ ∀ i j : ℕ, t ≤ i → t ≤ j → i % p = j % p →
        ∀ e : (syntacticExtAlgebra V L).O,
          (∃ c : Context V, (if coord = 0 then c.left.length else c.right.length) = i ∧
            0 < c.delta ∧ (syntacticHom V L).toFunO c = e) ↔
          (∃ c : Context V, (if coord = 0 then c.left.length else c.right.length) = j ∧
            0 < c.delta ∧ (syntacticHom V L).toFunO c = e) := by
    intro coord
    refine combine_ultimately_periodic
      (fun e n => ∃ c : Context V, (if coord = 0 then c.left.length else c.right.length) = n ∧
        0 < c.delta ∧ (syntacticHom V L).toFunO c = e) fun e => ?_
    let A := dvpaLeUp (syntacticHom V L) e
    have hfinLe : Finite (LeMonoid (SyntacticR V L) (syntacticExtAlgebra V L)) :=
      Finite.of_injective LeMonoid.val fun x y h => by cases x; cases y; cases h; rfl
    let feQ := finEnumOfFinite
      (LeMonoid (SyntacticR V L) (syntacticExtAlgebra V L) × Option Bool)
    let feΓ := finEnumOfFinite
      (Option (LeMonoid (SyntacticR V L) (syntacticExtAlgebra V L) × Option α) × Bool)
    let S2 := @dvpaMarkedParikhRep α _ _ feα feQ feΓ _ _ V A
    let S1 := projectSemilinear2 S2 coord
    obtain ⟨k, p, hp, hper⟩ := semilinearRep_ultimately_periodic_one S1
    have hsp := @dvpaMarkedParikhRep_spec α _ _ feα feQ _ feΓ _ V A
    have hmem : ∀ n : ℕ, (fun _ : Fin 1 => n) ∈ S1.toSet ↔
        ∃ c : Context V, (if coord = 0 then c.left.length else c.right.length) = n ∧
          0 < c.delta ∧ (syntacticHom V L).toFunO c = e := by
      intro n
      dsimp only [S1, S2]
      rw [mem_projectSemilinear2, hsp]
      simp only [A, Set.mem_ofPred_eq, dvpaLeUp_language]
      constructor
      · rintro ⟨q, ⟨u, v, ⟨c, hceq, hpos, hfe⟩, hq0, hq1⟩, hqn⟩
        obtain ⟨hl, hr⟩ := marked_split_length_eq hceq
        refine ⟨c, ?_, hpos, hfe⟩
        fin_cases coord <;> simp_all
      · rintro ⟨c, hlen, hpos, hfe⟩
        refine ⟨![c.left.length, c.right.length],
          ⟨c.left, c.right, ⟨c, rfl, hpos, hfe⟩, rfl, rfl⟩, ?_⟩
        fin_cases coord <;> simp_all
    exact ⟨k, p, hp, fun n hn => by rw [← hmem n, ← hmem (n + p)]; exact hper n hn⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, p, ht, hp, h⟩ := h1
    exact ⟨t, p, ht, hp, fun i j hi hj hm => Set.ext fun r => h i j hi hj hm r⟩
  · obtain ⟨t, p, ht, hp, h⟩ := h23 0
    exact ⟨t, p, ht, hp, fun i j hi hj hm => Set.ext fun e => by simpa using h i j hi hj hm e⟩
  · obtain ⟨t, p, ht, hp, h⟩ := h23 1
    exact ⟨t, p, ht, hp, fun i j hi hj hm => Set.ext fun e => by simpa using h i j hi hj hm e⟩

/-! ### Lemma `lemma quasi`: verification languages are regular and quasi-aperiodic -/

/-- Ultimately-periodic reduction $\theta_{t, p}(n)$ into $[0, t + p)$ (`longversion.tex:3946`). -/
private def thetaMod (t p n : ℕ) : ℕ :=
  if n < t then n else t + (n - t) % p

private theorem thetaMod_lt {t p : ℕ} (hp : 0 < p) (n : ℕ) : thetaMod t p n < t + p := by
  unfold thetaMod; split_ifs with h
  · omega
  · have := Nat.mod_lt (n - t) hp; omega

private theorem thetaMod_of_lt {t p n : ℕ} (hn : n < t + p) : thetaMod t p n = n := by
  unfold thetaMod; split_ifs with h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem thetaMod_eq_zero_iff {t p n : ℕ} (ht : 1 ≤ t) : thetaMod t p n = 0 ↔ n = 0 := by
  unfold thetaMod; split_ifs with h
  · rfl
  · constructor <;> intro h0 <;> omega

private theorem thetaMod_ge {t p n : ℕ} (hn : t ≤ n) : t ≤ thetaMod t p n := by
  have hnot : ¬ (n < t) := not_lt.mpr hn
  simp only [thetaMod, hnot, ↓reduceIte]; omega

private theorem thetaMod_mod {t p n : ℕ} : thetaMod t p n % p = n % p := by
  unfold thetaMod; split_ifs with h
  · rfl
  · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (not_lt.mp h)]

private theorem thetaMod_add_left {t p : ℕ} (a b : ℕ) :
    thetaMod t p (thetaMod t p a + b) = thetaMod t p (a + b) := by
  by_cases ha : a < t
  · simp [thetaMod, ha]
  · have hge : t ≤ a := not_lt.mp ha
    have hge' : t ≤ thetaMod t p a := thetaMod_ge hge
    have h1 : thetaMod t p a = t + (a - t) % p := by simp only [thetaMod, ha, ↓reduceIte]
    have hnot1 : ¬ (thetaMod t p a + b < t) := not_lt.mpr (by omega)
    have hnot2 : ¬ (a + b < t) := not_lt.mpr (by omega)
    have hL : thetaMod t p (thetaMod t p a + b) = t + (thetaMod t p a + b - t) % p := by
      set x := thetaMod t p a
      simp only [thetaMod, show ¬(x + b < t) from hnot1, ↓reduceIte]
    have hR : thetaMod t p (a + b) = t + (a + b - t) % p := by
      simp only [thetaMod, hnot2, ↓reduceIte]
    rw [hL, hR]; congr 1
    have hsub1 : thetaMod t p a + b - t = (a - t) % p + b := by omega
    have hsub2 : a + b - t = (a - t) + b := by omega
    rw [hsub1, hsub2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem thetaMod_add_right {t p : ℕ} (a b : ℕ) :
    thetaMod t p (a + thetaMod t p b) = thetaMod t p (a + b) := by
  rw [Nat.add_comm a (thetaMod t p b), thetaMod_add_left, Nat.add_comm]

private theorem pred_thetaMod_add_left {β : Type*} {P : ℕ → β → Prop} {t p : ℕ}
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) (a b : ℕ) (x : β) :
    P (thetaMod t p a + b) x ↔ P (a + b) x := by
  by_cases ha : a < t
  · simp [thetaMod, ha]
  · have hge : t ≤ a := not_lt.mp ha
    have hge' : t ≤ thetaMod t p a := thetaMod_ge hge
    exact hP _ _ (by omega) (by omega)
      (by rw [Nat.add_mod, thetaMod_mod, ← Nat.add_mod]) x

private theorem pred_thetaMod_add_right {β : Type*} {P : ℕ → β → Prop} {t p : ℕ}
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) (a b : ℕ) (x : β) :
    P (a + thetaMod t p b) x ↔ P (a + b) x := by
  rw [Nat.add_comm a (thetaMod t p b), pred_thetaMod_add_left hP, Nat.add_comm]

/-- Finite quasi-aperiodic monoid recognizing `verifLang P` when `P` is ultimately periodic with
threshold `t ≥ 1` and period `p > 0`. -/
private inductive VerifMonoid (β : Type*) (t p : ℕ) : Type _
  | dollars (k : Fin (t + p))
  | word (k₁ : Fin (t + p)) (b : β) (ok : Bool) (k₂ : Fin (t + p))
  deriving DecidableEq

private instance {β : Type*} [Finite β] (t p : ℕ) : Finite (VerifMonoid β t p) := by
  let f : VerifMonoid β t p → Fin (t + p) ⊕ (Fin (t + p) × β × Bool × Fin (t + p)) := fun x =>
    match x with
    | .dollars k => .inl k
    | .word k₁ b ok k₂ => .inr (k₁, b, ok, k₂)
  refine Finite.of_injective f fun x y h => ?_
  cases x <;> cases y <;> simp only [f] at h
  · cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

/-- Multiplication on `VerifMonoid β t p` parameterized by an ultimately periodic predicate `P`. -/
private noncomputable def verifMul {β : Type*} (P : ℕ → β → Prop) {t p : ℕ} (hp : 0 < p) :
    VerifMonoid β t p → VerifMonoid β t p → VerifMonoid β t p
  | .dollars k₁, .dollars k₂ => .dollars ⟨thetaMod t p (k₁.val + k₂.val), thetaMod_lt hp _⟩
  | .dollars k, .word k₁ b ok k₂ =>
      .word ⟨thetaMod t p (k.val + k₁.val), thetaMod_lt hp _⟩ b ok k₂
  | .word k₁ b ok k₂, .dollars k =>
      .word k₁ b ok ⟨thetaMod t p (k₂.val + k.val), thetaMod_lt hp _⟩
  | .word k₁ b₁ ok₁ k₂, .word k₃ b₂ ok₂ k₄ =>
      .word k₁ b₁
        (ok₁ && ok₂ && @decide (P (k₂.val + k₃.val) b₂) (Classical.propDecidable _)) k₄

/-- Wrapper attaching a `Monoid` instance to `VerifMonoid β t p` for a given periodic predicate. -/
private structure VerifMonoidInst {β : Type*} (P : ℕ → β → Prop) {t p : ℕ}
    (ht : 1 ≤ t) (hp : 0 < p)
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) where
  val : VerifMonoid β t p

private instance {β : Type*} [Finite β] {P : ℕ → β → Prop} {t p : ℕ}
    (ht : 1 ≤ t) (hp : 0 < p)
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) :
    Finite (VerifMonoidInst P ht hp hP) :=
  Finite.of_injective VerifMonoidInst.val fun a b h => by cases a; cases b; cases h; rfl

private noncomputable instance {β : Type*} {P : ℕ → β → Prop} {t p : ℕ}
    (ht : 1 ≤ t) (hp : 0 < p)
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) :
    Monoid (VerifMonoidInst P ht hp hP) where
  mul x y := ⟨verifMul P hp x.val y.val⟩
  one := ⟨.dollars ⟨0, by omega⟩⟩
  mul_assoc x y z := by
    cases x with | mk x =>
    cases y with | mk y =>
    cases z with | mk z =>
    apply congrArg VerifMonoidInst.mk
    change verifMul P hp (verifMul P hp x y) z = verifMul P hp x (verifMul P hp y z)
    cases x <;> cases y <;> cases z <;> simp only [verifMul]
    · congr 1; apply Fin.ext; dsimp only
      rw [thetaMod_add_left, thetaMod_add_right, Nat.add_assoc]
    · congr 1; apply Fin.ext; dsimp only
      rw [thetaMod_add_left, thetaMod_add_right, Nat.add_assoc]
    · congr 1; apply Fin.ext; dsimp only
      rw [thetaMod_add_left, thetaMod_add_right, Nat.add_assoc]
    · congr 1; congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      rw [pred_thetaMod_add_left hP, pred_thetaMod_add_right hP, Nat.add_assoc]
    · congr 1; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  one_mul x := by
    cases x with | mk x =>
    apply congrArg VerifMonoidInst.mk
    change verifMul P hp (.dollars ⟨0, by omega⟩) x = x
    cases x <;> simp only [verifMul, zero_add]
    · congr 1; apply Fin.ext; exact thetaMod_of_lt (by omega)
    · congr 1; apply Fin.ext; exact thetaMod_of_lt (by omega)
  mul_one x := by
    cases x with | mk x =>
    apply congrArg VerifMonoidInst.mk
    change verifMul P hp x (.dollars ⟨0, by omega⟩) = x
    cases x <;> simp only [verifMul, add_zero]
    · congr 1; apply Fin.ext; exact thetaMod_of_lt (by omega)
    · congr 1; apply Fin.ext; exact thetaMod_of_lt (by omega)

/-- Any verification language `verifLang P` with an ultimately periodic padding predicate `P` over
a finite alphabet is regular and has a quasi-aperiodic syntactic morphism. -/
theorem verifLang_regular_and_quasiAperiodic {β : Type} [Finite β] {P : ℕ → β → Prop}
    {t p : ℕ} (ht : 1 ≤ t) (hp : 0 < p)
    (hP : ∀ i j, t ≤ i → t ≤ j → i % p = j % p → ∀ b, P i b ↔ P j b) :
    (verifLang P).IsRegular ∧ IsQuasiAperiodicMonoidHom (verifLang P).homSyntacticMonoid := by
  classical
  let M := VerifMonoidInst P ht hp hP
  let h : FreeMonoid (Option β) →* M := FreeMonoid.lift fun x =>
    match x with
    | none => ⟨.dollars ⟨thetaMod t p 1, thetaMod_lt hp 1⟩⟩
    | some b => ⟨.word ⟨0, by omega⟩ b true ⟨0, by omega⟩⟩
  have hrep : ∀ k : ℕ, (h (FreeMonoid.ofList (List.replicate k none))).val =
      .dollars ⟨thetaMod t p k, thetaMod_lt hp k⟩ := by
    intro k
    induction k with
    | zero =>
      change (h 1).val = _
      rw [map_one]
      change VerifMonoid.dollars ⟨0, by omega⟩ = _
      congr 1; apply Fin.ext; exact (thetaMod_of_lt (by omega)).symm
    | succ k ih =>
      rw [List.replicate_succ, FreeMonoid.ofList_cons, map_mul]
      change verifMul P hp (h (FreeMonoid.of none)).val _ = _
      rw [ih]; simp only [h, FreeMonoid.lift_eval_of, verifMul]
      congr 1; apply Fin.ext; dsimp only
      rw [thetaMod_add_left, thetaMod_add_right, Nat.add_comm 1 k]
  have hpref_eq : ∀ (k : ℕ) (b : β),
      (h (FreeMonoid.ofList (List.replicate k none)) * h (FreeMonoid.ofList [some b])).val =
      .word ⟨thetaMod t p k, thetaMod_lt hp k⟩ b true ⟨0, by omega⟩ := fun k b => by
    change verifMul P hp (h (FreeMonoid.ofList (List.replicate k none))).val
      (h (FreeMonoid.ofList [some b])).val = _
    rw [hrep, FreeMonoid.ofList_singleton]
    simp only [h, FreeMonoid.lift_eval_of, verifMul, add_zero]
    congr 1; apply Fin.ext; dsimp only; exact thetaMod_add_left k 0
  let F : Set M := { m |
    match m.val with
    | .dollars k => k.val = 0
    | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b }
  have hrec : ∀ w : List (Option β), w ∈ verifLang P ↔ h (FreeMonoid.ofList w) ∈ F := by
    intro w
    constructor
    · intro hw
      induction hw with
      | nil =>
        change (match (h 1).val with
          | .dollars k => k.val = 0
          | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b)
        rw [map_one]
      | @cons k b rest hPkb _ ih =>
        rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul]
        have hPk' : P (thetaMod t p k) b := by
          simpa using (pred_thetaMod_add_left hP k 0 b).mpr (by simpa using hPkb)
        change match verifMul P hp (h (FreeMonoid.ofList (List.replicate k none)) *
            h (FreeMonoid.ofList [some b])).val (h (FreeMonoid.ofList rest)).val with
          | .dollars k => k.val = 0
          | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b
        rw [hpref_eq]
        change match (h (FreeMonoid.ofList rest)).val with
          | .dollars k => k.val = 0
          | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b at ih
        cases hrv : (h (FreeMonoid.ofList rest)).val with
        | dollars k₂ =>
          rw [hrv] at ih; dsimp only at ih
          simp only [verifMul, zero_add]
          exact ⟨trivial, by rw [ih]; exact (thetaMod_eq_zero_iff ht).mpr rfl, hPk'⟩
        | word k₁' b' ok' k₂' =>
          rw [hrv] at ih; dsimp only at ih
          obtain ⟨hok', hk₂', hP'⟩ := ih
          simp only [verifMul, hok', hk₂', zero_add, Bool.true_and, decide_eq_true hP']
          exact ⟨trivial, trivial, hPk'⟩
    · induction hn : w.length using Nat.strong_induction_on generalizing w with
      | ind n ih =>
        intro hmem
        by_cases hall : ∀ x ∈ w, x = none
        · have hwrep : w = List.replicate w.length none := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
          rw [hwrep] at hmem ⊢
          change match (h (FreeMonoid.ofList (List.replicate w.length none))).val with
            | .dollars k => k.val = 0
            | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b at hmem
          rw [hrep w.length] at hmem; dsimp only at hmem
          have hw0 : w.length = 0 := (thetaMod_eq_zero_iff ht).mp hmem
          rw [hw0]; exact VerifMem.nil
        · push Not at hall
          have hfirst : ∃ (k : ℕ) (b : β) (rest : List (Option β)),
              w = List.replicate k none ++ [some b] ++ rest := by
            clear ih hmem hn
            induction w with
            | nil => obtain ⟨_, hx, _⟩ := hall; cases hx
            | cons x t iht =>
              cases x with
              | some b => exact ⟨0, b, t, rfl⟩
              | none =>
                have ht_ex : ∃ y ∈ t, y ≠ none := by
                  obtain ⟨y, hy, hne⟩ := hall
                  rcases List.mem_cons.mp hy with rfl | hyt
                  · exact absurd rfl hne
                  · exact ⟨y, hyt, hne⟩
                obtain ⟨k, b, rest, hteq⟩ := iht ht_ex
                exact ⟨k + 1, b, rest, by rw [List.replicate_succ, List.cons_append,
                  List.cons_append, hteq]⟩
          obtain ⟨k, b, rest, rfl⟩ := hfirst
          rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, map_mul, map_mul] at hmem
          change match verifMul P hp (h (FreeMonoid.ofList (List.replicate k none)) *
              h (FreeMonoid.ofList [some b])).val (h (FreeMonoid.ofList rest)).val with
            | .dollars k => k.val = 0
            | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b at hmem
          rw [hpref_eq] at hmem
          cases hrv : (h (FreeMonoid.ofList rest)).val with
          | dollars k₂ =>
            rw [hrv] at hmem
            simp only [verifMul, zero_add] at hmem
            obtain ⟨_, hk₂0, hPk'⟩ := hmem
            have hk₂_zero : k₂.val = 0 := by rwa [thetaMod_of_lt k₂.isLt] at hk₂0
            have hPk : P k b := by
              have := (pred_thetaMod_add_left hP k 0 b).mp (by simpa using hPk')
              simpa using this
            have hrestF : h (FreeMonoid.ofList rest) ∈ F := by
              change match (h (FreeMonoid.ofList rest)).val with
                | .dollars k => k.val = 0
                | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b
              rw [hrv]; exact hk₂_zero
            exact VerifMem.cons k b hPk (ih rest.length (by simp [← hn]; omega) rest rfl hrestF)
          | word k₁' b' ok' k₂' =>
            rw [hrv] at hmem
            simp only [verifMul, zero_add, Bool.true_and, Bool.and_eq_true,
              decide_eq_true_iff] at hmem
            obtain ⟨⟨hok', hP'⟩, hk₂', hPk'⟩ := hmem
            have hPk : P k b := by
              have := (pred_thetaMod_add_left hP k 0 b).mp (by simpa using hPk')
              simpa using this
            have hrestF : h (FreeMonoid.ofList rest) ∈ F := by
              change match (h (FreeMonoid.ofList rest)).val with
                | .dollars k => k.val = 0
                | .word k₁ b ok k₂ => ok = true ∧ k₂.val = 0 ∧ P k₁.val b
              rw [hrv]; exact ⟨hok', hk₂', hP'⟩
            exact VerifMem.cons k b hPk (ih rest.length (by simp [← hn]; omega) rest rfl hrestF)
  have hqa : IsQuasiAperiodicMonoidHom h := by
    intro m S hSsub hSgrp x₀ hx₀ y₀ hy₀
    let x : LocalGroup hSgrp := ⟨x₀, hx₀⟩
    let y : LocalGroup hSgrp := ⟨y₀, hy₀⟩
    suffices hxy : x = y from congrArg LocalGroup.val hxy
    have hword_pow : ∀ a : M, (∃ k₁ b ok k₂, a.val = .word k₁ b ok k₂) → a * a * a = a * a := by
      rintro ⟨val⟩ ⟨k₁, b, ok, k₂, rfl⟩
      have hmv : ∀ u v : M, (u * v).val = verifMul P hp u.val v.val := fun _ _ => rfl
      apply congrArg VerifMonoidInst.mk
      rw [hmv]; simp only [verifMul]
      cases ok <;> simp
    have hdol_unique : ∀ a : M, a ∈ S → (∃ k, a.val = .dollars k) →
        a.val = .dollars ⟨thetaMod t p m, thetaMod_lt hp m⟩ := by
      intro a ha ⟨k, hk⟩
      obtain ⟨w, hwlen, rfl⟩ := hSsub ha
      have hall : ∀ c ∈ w, c = none := by
        intro c hc
        by_contra hne
        cases c with
        | none => exact hne rfl
        | some b =>
          obtain ⟨u, v, rfl⟩ := List.append_of_mem hc
          have hmul : ∃ k₁ b' ok k₂, (h (FreeMonoid.ofList (u ++ some b :: v))).val =
              .word k₁ b' ok k₂ := by
            have hstep : ∀ (x y : M), (∃ k₁ b' ok k₂, x.val = .word k₁ b' ok k₂) →
                ∃ k₁ b' ok k₂, (x * y).val = .word k₁ b' ok k₂ := by
              rintro ⟨_⟩ ⟨yv⟩ ⟨k₁, b', ok, k₂, rfl⟩
              cases yv <;> exact ⟨_, _, _, _, rfl⟩
            have hstepL : ∀ (x y : M), (∃ k₁ b' ok k₂, y.val = .word k₁ b' ok k₂) →
                ∃ k₁ b' ok k₂, (x * y).val = .word k₁ b' ok k₂ := by
              rintro ⟨xv⟩ ⟨_⟩ ⟨k₁, b', ok, k₂, rfl⟩
              cases xv <;> exact ⟨_, _, _, _, rfl⟩
            rw [FreeMonoid.ofList_append, FreeMonoid.ofList_cons, map_mul, map_mul]
            exact hstepL _ _ (hstep _ _ ⟨⟨0, by omega⟩, b, true, ⟨0, by omega⟩, rfl⟩)
          obtain ⟨_, _, _, _, hbad⟩ := hmul
          rw [hk] at hbad; cases hbad
      have hwrep : w = List.replicate m none := List.eq_replicate_iff.mpr ⟨hwlen, hall⟩
      rw [hwrep, hrep]
    cases hx : x.val.val with
    | dollars kx =>
      cases hy : y.val.val with
      | dollars ky =>
        apply LocalGroup.ext
        have hxv : x.val.val = y.val.val :=
          (hdol_unique x.val x.mem ⟨kx, hx⟩).trans (hdol_unique y.val y.mem ⟨ky, hy⟩).symm
        cases hx0 : x.val; cases hy0 : y.val
        rw [hx0, hy0] at hxv; exact congrArg VerifMonoidInst.mk hxv
      | word k₁ b ok k₂ =>
        obtain ⟨g, hg⟩ : ∃ g : LocalGroup hSgrp, y * g = x := ⟨y⁻¹ * x, by simp⟩
        have hmul_word : ∃ a₁ b' o' a₂, (y * g).val.val = .word a₁ b' o' a₂ := by
          change ∃ a₁ b' o' a₂, verifMul P hp y.val.val g.val.val = _
          rw [hy]; cases g.val.val <;> exact ⟨_, _, _, _, rfl⟩
        obtain ⟨_, _, _, _, hbad⟩ := hmul_word
        rw [hg, hx] at hbad; cases hbad
    | word k₁ b ok k₂ =>
      have h1 : ∀ z : LocalGroup hSgrp, (∃ a₁ b' o' a₂, z.val.val = .word a₁ b' o' a₂) →
          z = 1 := by
        intro z hzw
        have h3 : z * z * z = z * z := LocalGroup.ext (hword_pow z.val hzw)
        simpa [mul_assoc] using h3
      have hyw : ∃ a₁ b' o' a₂, y.val.val = .word a₁ b' o' a₂ := by
        cases hy : y.val.val with
        | word a₁ b' o' a₂ => exact ⟨a₁, b', o', a₂, rfl⟩
        | dollars ky =>
          obtain ⟨g, hg⟩ : ∃ g : LocalGroup hSgrp, x * g = y := ⟨x⁻¹ * y, by simp⟩
          have hmul_word : ∃ a₁ b' o' a₂, (x * g).val.val = .word a₁ b' o' a₂ := by
            change ∃ a₁ b' o' a₂, verifMul P hp x.val.val g.val.val = _
            rw [hx]; cases g.val.val <;> exact ⟨_, _, _, _, rfl⟩
          obtain ⟨_, _, _, _, hbad⟩ := hmul_word
          rw [hg, hy] at hbad; cases hbad
      rw [h1 x ⟨k₁, b, ok, k₂, hx⟩, h1 y hyw]
  exact isRegular_and_quasiAperiodic_of_monoidHom h hqa F hrec

/-- **Lemma `lemma quasi`** (`longversion.tex:3933`, horizontal part): $\mathcal{V}_{\varphi_L}$ is
a regular language with a quasi-aperiodic syntactic morphism. -/
theorem evalHorizVerifLang_quasiAperiodic {α : Type} [Finite α] {V : VPAlphabet α}
    {L : Language α} (hLwm : ∀ w ∈ L, WellMatched V w) (hfin : Finite (SyntacticR V L)) :
    (evalHorizVerifLang V L).IsRegular ∧
      IsQuasiAperiodicMonoidHom (evalHorizVerifLang V L).homSyntacticMonoid := by
  obtain ⟨⟨t, p, ht, hp, hper⟩, _, _⟩ := ext_morphism_stability hLwm hfin
  refine verifLang_regular_and_quasiAperiodic ht hp fun i j hi hj hmod s => ?_
  have hEq := hper (i + 1) (j + 1) (by omega) (by omega)
    (by rw [Nat.add_mod, hmod, ← Nat.add_mod])
  have hm : s.1 ∈ { r : SyntacticR V L | ∃ w : WellMatchedWord V,
      w.val.length = i + 1 ∧ (syntacticHom V L).toFunR w = r } ↔
    s.1 ∈ { r : SyntacticR V L | ∃ w : WellMatchedWord V,
      w.val.length = j + 1 ∧ (syntacticHom V L).toFunR w = r } := by rw [hEq]
  exact hm

/-- **Lemma `lemma quasi`** (`longversion.tex:3933`, vertical part): $\mathcal{V}_{\psi_L}$ is a
regular language with a quasi-aperiodic syntactic morphism. -/
theorem evalVertVerifLang_quasiAperiodic {α : Type} [Finite α] {V : VPAlphabet α}
    {L : Language α} (hLwm : ∀ w ∈ L, WellMatched V w) (hfin : Finite (SyntacticR V L)) :
    (evalVertVerifLang V L).IsRegular ∧
      IsQuasiAperiodicMonoidHom (evalVertVerifLang V L).homSyntacticMonoid := by
  have hfinEnd : Finite (Function.End (SyntacticR V L)) :=
    inferInstanceAs (Finite (SyntacticR V L → SyntacticR V L))
  have : Finite (syntacticExtAlgebra V L).O := Subtype.finite
  obtain ⟨_, ⟨t, p, ht, hp, hper⟩, _⟩ := ext_morphism_stability hLwm hfin
  refine verifLang_regular_and_quasiAperiodic ht hp fun i j hi hj hmod f => ?_
  have hEq := hper (i + 1) (j + 1) (by omega) (by omega)
    (by rw [Nat.add_mod, hmod, ← Nat.add_mod])
  have hm : f.1 ∈ { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
      c.left.length = i + 1 ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e } ↔
    f.1 ∈ { e : (syntacticExtAlgebra V L).O | ∃ c : Context V,
      c.left.length = j + 1 ∧ 0 < c.delta ∧ (syntacticHom V L).toFunO c = e } := by rw [hEq]
  exact hm

end Papers.arxiv_2302_13116
