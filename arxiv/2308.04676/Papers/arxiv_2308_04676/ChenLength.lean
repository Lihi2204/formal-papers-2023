module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.Preliminaries

/-!
# Flexible-Length Generalized Boolean Function Family (`arXiv:2308.04676v1`, Lemma 3.1 Setup)

This module defines Chen's even-$q$ generalized Boolean function family and proves its length
bound and binary bit-flip truncation-range preservation lemma used in Section 3 of Hongyang Xiao
and Xiwang Cao, *"New Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary
Code Sets Based on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.chenBaseGBF`, `Papers.arxiv_2308_04676.chenMemberGBF`,
  `Papers.arxiv_2308_04676.chenLength`, `Papers.arxiv_2308_04676.chenGCS`: even-$q$
  generalized Boolean function family $\mathcal{F}$ of size $2^{k+1}$ and flexible length
  $L = 2^{m-1} + \sum_{\alpha=1}^{k-1} a_\alpha 2^{\pi(m-k+\alpha)-1} + 2^v$.
* `Papers.arxiv_2308_04676.chenLength_le_pow`: bound $L \le 2^m$ when $\pi$ is strictly
  increasing on the top $k$ indices and fixes $m - 1$.
* `Papers.arxiv_2308_04676.chen_case2_shift_lt`: truncation-range preservation for the binary
  bit-flip involution on path coordinates.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 3):
  - Lemma 3.1 (`\label{2}`, lines 158–176): `chenBaseGBF`, `chenBaseGBF_def`,
    `chenBaseGBF_apply`, `chenMemberGBF`, `chenMemberGBF_def`, `chenMemberGBF_apply`,
    `chenLength`, `chenLength_def`, `chenGCS`, `chenGCS_def`, `chenGCS_apply`,
    `chenLength_le_pow`, `chen_case2_shift_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section ChenLength

private lemma val_le_of_strictMono {t : ℕ} (f : Fin t → ℕ) (hf : StrictMono f) :
    ∀ (v : ℕ) (hv : v < t), v ≤ f ⟨v, hv⟩ := by
  intro v
  induction v with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ v ih =>
    intro hv
    have hv' : v < t := Nat.lt_of_succ_lt hv
    have hlt : f ⟨v, hv'⟩ < f ⟨v + 1, hv⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self v))
    have hle := ih hv'
    omega

private lemma sum_pow_two_strictMono_le {t N : ℕ} (ht : t ≤ N) (f : Fin t → ℕ)
    (hf : StrictMono f) (hN : ∀ i, f i < N) :
    ∑ i : Fin t, 2 ^ (f i) ≤ 2 ^ N - 2 ^ (N - t) := by
  induction t generalizing N with
  | zero =>
    simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    let last : Fin (t + 1) := Fin.last t
    have hlast_lt : f last < N := hN last
    have htle : t ≤ f last := val_le_of_strictMono f hf t (Nat.lt_succ_self t)
    have hcast_lt : ∀ i : Fin t, f i.castSucc < f last :=
      fun i ↦ hf (Fin.castSucc_lt_last i)
    have ih_le := ih htle (fun i ↦ f i.castSucc)
      (fun a b hab ↦ hf (Fin.castSucc_lt_castSucc_iff.mpr hab)) hcast_lt
    have hpow_le : 2 ^ (f last - t) ≤ 2 ^ (f last) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hstep : (∑ i : Fin t, 2 ^ f i.castSucc) + 2 ^ f last ≤
        2 ^ (f last + 1) - 2 ^ (f last - t) := by
      rw [pow_succ']
      omega
    let d := (N - 1) - f last
    have hN_eq : N = (f last + 1) + d := by omega
    have hNsub_eq : N - (t + 1) = (f last - t) + d := by omega
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hmul_le : (2 ^ (f last + 1) - 2 ^ (f last - t)) * 1 ≤
        (2 ^ (f last + 1) - 2 ^ (f last - t)) * 2 ^ d :=
      Nat.mul_le_mul_left _ h2d
    rw [mul_one, Nat.mul_sub_right_distrib, ← pow_add, ← pow_add, ← hN_eq, ← hNsub_eq] at hmul_le
    exact le_trans hstep hmul_le

private lemma binary_decomp_at_bit (n r : ℕ) :
    n = (n / 2 ^ (r + 1)) * 2 ^ (r + 1) + ((n / 2 ^ r) % 2) * 2 ^ r + n % 2 ^ r := by
  have h1 := Nat.div_add_mod n (2 ^ r)
  have h2 := Nat.div_add_mod (n / 2 ^ r) 2
  have h3 : n / 2 ^ r / 2 = n / 2 ^ (r + 1) := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]
  rw [h3] at h2
  calc
    n = 2 ^ r * (n / 2 ^ r) + n % 2 ^ r := h1.symm
    _ = 2 ^ r * (2 * (n / 2 ^ (r + 1)) + (n / 2 ^ r) % 2) + n % 2 ^ r := by
      conv_lhs => rw [← h2]
    _ = (n / 2 ^ (r + 1)) * (2 ^ r * 2) + ((n / 2 ^ r) % 2) * 2 ^ r + n % 2 ^ r := by ring
    _ = (n / 2 ^ (r + 1)) * 2 ^ (r + 1) + ((n / 2 ^ r) % 2) * 2 ^ r + n % 2 ^ r := by
      rw [← pow_succ]

private lemma sum_pow_two_Ico_add {v r : ℕ} (hvr : v ≤ r) :
    (∑ s ∈ Finset.Ico v r, 2 ^ s) + 2 ^ v = 2 ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hvr
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), pow_succ']
    omega

/-- Base generalized Boolean function $f$ on $m$ variables with $k$ deleted path vertices:
$$f(x) = \frac{q}{2}\sum_{s=0}^{m-k-2} x_{\pi(s)}x_{\pi(s+1)}
  + \sum_{\alpha=0}^{k-1}\sum_{s=0}^{m-k-1} c_{\alpha, s} x_{\pi(m-k+\alpha)}x_{\pi(s)}
  + \sum_{s=0}^{m-1} c_s x_s + c_0.$$ -/
def chenBaseGBF (q m k : ℕ) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q) :
    ExtendedBooleanFun q m :=
  fun x ↦
    ((q / 2 : ℕ) : ZMod q) *
      (∑ s : Fin (m - k - 1),
        x (π ⟨s.val, by omega⟩) * x (π ⟨s.val + 1, by omega⟩)) +
    (∑ α : Fin k, ∑ s : Fin (m - k),
      c₂ α s * x (π ⟨m - k + α.val, by omega⟩) * x (π ⟨s.val, by omega⟩)) +
    (∑ s : Fin m, c₁ s * x s) + c₀

/-- Unapplied definitional equation for `chenBaseGBF`. -/
theorem chenBaseGBF_def (q m k : ℕ) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q) :
    chenBaseGBF q m k hk π c₂ c₁ c₀ =
      fun x ↦
        ((q / 2 : ℕ) : ZMod q) *
          (∑ s : Fin (m - k - 1),
            x (π ⟨s.val, by omega⟩) * x (π ⟨s.val + 1, by omega⟩)) +
        (∑ α : Fin k, ∑ s : Fin (m - k),
          c₂ α s * x (π ⟨m - k + α.val, by omega⟩) * x (π ⟨s.val, by omega⟩)) +
        (∑ s : Fin m, c₁ s * x s) + c₀ := rfl

/-- Pointwise evaluation equation for `chenBaseGBF`. -/
@[simp]
theorem chenBaseGBF_apply (q m k : ℕ) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (x : Fin m → ZMod q) :
    chenBaseGBF q m k hk π c₂ c₁ c₀ x =
      ((q / 2 : ℕ) : ZMod q) *
        (∑ s : Fin (m - k - 1),
          x (π ⟨s.val, by omega⟩) * x (π ⟨s.val + 1, by omega⟩)) +
      (∑ α : Fin k, ∑ s : Fin (m - k),
        c₂ α s * x (π ⟨m - k + α.val, by omega⟩) * x (π ⟨s.val, by omega⟩)) +
      (∑ s : Fin m, c₁ s * x s) + c₀ := rfl

/-- Sequence-set member $f_n$ ($0 \le n < 2^{k+1}$) built from `chenBaseGBF` by adding binary
linear offsets on the $k$ deleted vertices and the initial path vertex:
$$f_n(x) = f(x) + \frac{q}{2}\sum_{\alpha=0}^{k-1} d_\alpha x_{\pi(m-k+\alpha)}
  + \frac{q}{2} d_k x_{\pi(0)}.$$ -/
def chenMemberGBF (q m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (n : Fin (2 ^ (k + 1))) :
    ExtendedBooleanFun q m :=
  fun x ↦
    chenBaseGBF q m k hk π c₂ c₁ c₀ x +
    ((q / 2 : ℕ) : ZMod q) *
      (∑ α : Fin k,
        bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
          x (π ⟨m - k + α.val, by omega⟩)) +
    ((q / 2 : ℕ) : ZMod q) *
      bitZMod q (qDigits 2 (k + 1) n.val ⟨k, by omega⟩) *
        x (π ⟨0, hm⟩)

/-- Unapplied definitional equation for `chenMemberGBF`. -/
theorem chenMemberGBF_def (q m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (n : Fin (2 ^ (k + 1))) :
    chenMemberGBF q m k hm hk π c₂ c₁ c₀ n =
      fun x ↦
        chenBaseGBF q m k hk π c₂ c₁ c₀ x +
        ((q / 2 : ℕ) : ZMod q) *
          (∑ α : Fin k,
            bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
              x (π ⟨m - k + α.val, by omega⟩)) +
        ((q / 2 : ℕ) : ZMod q) *
          bitZMod q (qDigits 2 (k + 1) n.val ⟨k, by omega⟩) *
            x (π ⟨0, hm⟩) := rfl

/-- Pointwise evaluation equation for `chenMemberGBF`. -/
@[simp]
theorem chenMemberGBF_apply (q m k : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (n : Fin (2 ^ (k + 1))) (x : Fin m → ZMod q) :
    chenMemberGBF q m k hm hk π c₂ c₁ c₀ n x =
      chenBaseGBF q m k hk π c₂ c₁ c₀ x +
      ((q / 2 : ℕ) : ZMod q) *
        (∑ α : Fin k,
          bitZMod q (qDigits 2 (k + 1) n.val ⟨α.val, by omega⟩) *
            x (π ⟨m - k + α.val, by omega⟩)) +
      ((q / 2 : ℕ) : ZMod q) *
        bitZMod q (qDigits 2 (k + 1) n.val ⟨k, by omega⟩) *
          x (π ⟨0, hm⟩) := rfl

/-- Flexible truncation length
$L = 2^{m-1} + \sum_{\alpha=0}^{k-2} a_\alpha 2^{\pi(m-k+\alpha)} + 2^v$. -/
def chenLength (m k v : ℕ) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (a : Fin (k - 1) → Fin 2) : ℕ :=
  2 ^ (m - 1) +
    (∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val) +
    2 ^ v

/-- Definitional equation for `chenLength`. -/
theorem chenLength_def (m k v : ℕ) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (a : Fin (k - 1) → Fin 2) :
    chenLength m k v hk π a =
      2 ^ (m - 1) +
        (∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val) +
        2 ^ v := rfl

/-- Truncated generalized Boolean function sequence family $\mathcal{F}$ of size $2^{k+1}$ and
length `chenLength`. -/
def chenGCS (q m k v : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (a : Fin (k - 1) → Fin 2) :
    Fin (2 ^ (k + 1)) → Fin (chenLength m k v hk π a) → ZMod q :=
  fun n ↦ gbfSeq q m (chenLength m k v hk π a) (chenMemberGBF q m k hm hk π c₂ c₁ c₀ n)

/-- Unapplied definitional equation for `chenGCS`. -/
theorem chenGCS_def (q m k v : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (a : Fin (k - 1) → Fin 2) :
    chenGCS q m k v hm hk π c₂ c₁ c₀ a =
      fun n ↦ gbfSeq q m (chenLength m k v hk π a) (chenMemberGBF q m k hm hk π c₂ c₁ c₀ n) := rfl

/-- Pointwise evaluation equation for `chenGCS`. -/
@[simp]
theorem chenGCS_apply (q m k v : ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (c₂ : Fin k → Fin (m - k) → ZMod q) (c₁ : Fin m → ZMod q) (c₀ : ZMod q)
    (a : Fin (k - 1) → Fin 2) (n : Fin (2 ^ (k + 1)))
    (i : Fin (chenLength m k v hk π a)) :
    chenGCS q m k v hm hk π c₂ c₁ c₀ a n i =
      gbfSeq q m (chenLength m k v hk π a) (chenMemberGBF q m k hm hk π c₂ c₁ c₀ n) i := rfl

/-- Length bound `chenLength m k v hk π a ≤ 2 ^ m` whenever `1 ≤ k ≤ m`, `v ≤ m - k`, and
`π` is strictly increasing on `{m - k, …, m - 1}` with `π(m - 1) = m - 1`. -/
theorem chenLength_le_pow {m k v : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (hv : v ≤ m - k)
    (π : Equiv.Perm (Fin m))
    (hπ1 : (∀ a b : Fin k, a < b → π ⟨m - k + a.val, by omega⟩ < π ⟨m - k + b.val, by omega⟩) ∧
      π ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (a : Fin (k - 1) → Fin 2) :
    chenLength m k v hk π a ≤ 2 ^ m := by
  rw [chenLength_def]
  have hm1 : 1 ≤ m := by omega
  have hsum_le : (∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val) ≤
      ∑ α : Fin (k - 1), 2 ^ (π ⟨m - k + α.val, by omega⟩).val := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have ha : (a α).val ≤ 1 := Nat.le_pred_of_lt (a α).isLt
    have hmul := Nat.mul_le_mul_right (2 ^ (π ⟨m - k + α.val, by omega⟩).val) ha
    simpa using hmul
  have hpow_m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have hsplit : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hsplit, pow_succ']
    omega
  rcases eq_or_lt_of_le hk with rfl | hkm
  · have hv0 : v = 0 := by omega
    subst hv0
    have hsub0 : ∀ (t : ℕ) (ht : t < k), (⟨k - k + t, by omega⟩ : Fin k) = ⟨t, ht⟩ :=
      fun t ht ↦ Fin.ext (by dsimp; omega)
    have hinj : Function.Injective (fun α : Fin (k - 1) ↦
        (⟨(π ⟨α.val, by omega⟩).val, by
          have hlt0 := hπ1.1 ⟨α.val, by omega⟩ ⟨k - 1, by omega⟩ (Fin.mk_lt_mk.mpr α.isLt)
          rw [hsub0 α.val (by omega), hsub0 (k - 1) (by omega), hπ1.2] at hlt0
          exact Fin.mk_lt_mk.mp hlt0⟩ : Fin (k - 1))) := by
      intro α β h
      dsimp only at h
      have hval : (π ⟨α.val, by omega⟩).val = (π ⟨β.val, by omega⟩).val := by
        simpa using congrArg Fin.val h
      have hinjπ := π.injective (Fin.ext hval)
      have hv := Fin.mk.inj hinjπ
      exact Fin.ext hv
    let g : Fin (k - 1) ↪ Fin (k - 1) := ⟨_, hinj⟩
    have himg : (∑ α : Fin (k - 1), 2 ^ (π ⟨α.val, by omega⟩).val) ≤
        ∑ j : Fin (k - 1), 2 ^ j.val := by
      have h1 : (∑ α : Fin (k - 1), 2 ^ (π ⟨α.val, by omega⟩).val) =
          ∑ j ∈ Finset.univ.map g, 2 ^ j.val := by
        rw [Finset.sum_map]
        rfl
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ Nat.zero_le _)
    have hgeom : (∑ j : Fin (k - 1), 2 ^ j.val) + 1 = 2 ^ (k - 1) := by
      clear hsum_le hpow_m hinj g himg
      induction (k - 1) with
      | zero => simp
      | succ t ih =>
        rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ']
        simp only [Fin.val_castSucc]
        omega
    have hsum_le0 : (∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨α.val, by omega⟩).val) ≤
        ∑ α : Fin (k - 1), 2 ^ (π ⟨α.val, by omega⟩).val := by
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have ha : (a α).val ≤ 1 := Nat.le_pred_of_lt (a α).isLt
      simpa using Nat.mul_le_mul_right (2 ^ (π ⟨α.val, by omega⟩).val) ha
    have h0 : (∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨k - k + α.val, by omega⟩).val) =
        ∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨α.val, by omega⟩).val := by
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hsub0 α.val (by omega)]
    have hpow0 : (2 ^ 0 : ℕ) = 1 := rfl
    rw [h0, hpow0]
    omega
  · let e : Fin (k - 1) → ℕ := fun α ↦ (π ⟨m - k + α.val, by omega⟩).val
    have he_strict : StrictMono e := by
      intro α β hab
      have h1 := hπ1.1 ⟨α.val, by omega⟩ ⟨β.val, by omega⟩ (Fin.mk_lt_mk.mpr hab)
      have ha_eq : (⟨m - k + ↑(⟨α.val, by omega⟩ : Fin k), by omega⟩ : Fin m) =
          ⟨m - k + α.val, by omega⟩ := Fin.ext rfl
      have hb_eq : (⟨m - k + ↑(⟨β.val, by omega⟩ : Fin k), by omega⟩ : Fin m) =
          ⟨m - k + β.val, by omega⟩ := Fin.ext rfl
      rw [ha_eq, hb_eq] at h1
      exact h1
    have he_lt : ∀ α : Fin (k - 1), e α < m - 1 := by
      intro α
      have h1 := hπ1.1 ⟨α.val, by omega⟩ ⟨k - 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      have ha_eq : (⟨m - k + ↑(⟨α.val, by omega⟩ : Fin k), by omega⟩ : Fin m) =
          ⟨m - k + α.val, by omega⟩ := Fin.ext rfl
      have hb_eq : (⟨m - k + ↑(⟨k - 1, by omega⟩ : Fin k), by omega⟩ : Fin m) =
          ⟨m - 1, by omega⟩ := by
        ext
        dsimp
        omega
      rw [ha_eq, hb_eq, hπ1.2] at h1
      exact Fin.mk_lt_mk.mp h1
    have hle_diff := sum_pow_two_strictMono_le (by omega : k - 1 ≤ m - 1) e he_strict he_lt
    have hsub_eq : (m - 1) - (k - 1) = m - k := by omega
    rw [hsub_eq] at hle_diff
    dsimp only [e] at hle_diff
    have hv_le : 2 ^ v ≤ 2 ^ (m - k) := Nat.pow_le_pow_right (by decide) hv
    have hpow_mk : 2 ^ (m - k) ≤ 2 ^ (m - 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hk1 m)
    omega

private lemma chen_condition3_iter {m k : ℕ} (hk : k ≤ m) (π : Equiv.Perm (Fin m))
    (hπ3 : ∀ α : Fin (k - 1), ∀ t : Fin (m - k), 1 ≤ t.val →
      π ⟨t.val, by omega⟩ < π ⟨m - k + α.val, by omega⟩ →
      π ⟨t.val - 1, by omega⟩ < π ⟨m - k + α.val, by omega⟩)
    (α : Fin (k - 1)) {s₁ t : ℕ} (hs₁ : 1 ≤ s₁) (hst : s₁ ≤ t) (htm : t < m - k)
    (hlt : π ⟨t, by omega⟩ < π ⟨m - k + α.val, by omega⟩) :
    π ⟨s₁ - 1, by omega⟩ < π ⟨m - k + α.val, by omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hst
  induction d with
  | zero =>
    have h0 : (⟨0 + s₁, by omega⟩ : Fin m) = ⟨s₁, by omega⟩ := by
      ext
      dsimp
      omega
    rw [h0] at hlt
    exact hπ3 α ⟨s₁, by omega⟩ hs₁ hlt
  | succ d ih =>
    have hstep := hπ3 α ⟨d + 1 + s₁, htm⟩ (by dsimp; omega) hlt
    have hpred : (⟨d + 1 + s₁ - 1, by omega⟩ : Fin m) = ⟨d + s₁, by omega⟩ := by
      ext
      dsimp
      omega
    rw [hpred] at hstep
    exact ih (by omega) (by omega) hstep

/-- Truncation-bound preservation under predecessor bit-flipping: when $\pi$ satisfies the
top-index monotonicity, low-block invariance, and path-below-top predecessor hypotheses, if
$i < j < L$ and $i, j$ agree on all top coordinates $\pi(m - k + \alpha)$ and all path coordinates
$\pi(t)$ for $t < s_1$ ($s_1 \ge 1$), then flipping bit $\pi(s_1 - 1)$ in $j$ keeps $j' < L$. -/
theorem chen_case2_shift_lt {m k v : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) (hv : v ≤ m - k)
    (π : Equiv.Perm (Fin m))
    (hπ1 : (∀ a b : Fin k, a < b → π ⟨m - k + a.val, by omega⟩ < π ⟨m - k + b.val, by omega⟩) ∧
      π ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩)
    (hπ2 : 0 < v → ∀ s : Fin m, s.val < v ↔ (π s).val < v)
    (hπ3 : ∀ α : Fin (k - 1), ∀ t : Fin (m - k), 1 ≤ t.val →
      π ⟨t.val, by omega⟩ < π ⟨m - k + α.val, by omega⟩ →
      π ⟨t.val - 1, by omega⟩ < π ⟨m - k + α.val, by omega⟩)
    (a : Fin (k - 1) → Fin 2)
    (i j : ℕ) (hij : i < j) (hjL : j < chenLength m k v hk π a)
    (s₁ : Fin (m - k)) (hs₁ : 1 ≤ s₁.val)
    (hagree_top : ∀ α : Fin k,
      qDigit 2 i (π ⟨m - k + α.val, by omega⟩).val =
        qDigit 2 j (π ⟨m - k + α.val, by omega⟩).val)
    (hagree_prev : ∀ t : Fin (m - k), t.val < s₁.val →
      qDigit 2 i (π ⟨t.val, by omega⟩).val =
        qDigit 2 j (π ⟨t.val, by omega⟩).val) :
    qShiftDigit 2 m j (π ⟨s₁.val - 1, by omega⟩) 1 <
      chenLength m k v hk π a := by
  let L := chenLength m k v hk π a
  have hs₁_lt : s₁.val < m - k := s₁.isLt
  have hLm : L ≤ 2 ^ m := chenLength_le_pow hk1 hk hv π hπ1 a
  have hj2m : j < 2 ^ m := lt_of_lt_of_le hjL hLm
  let s_star := π ⟨s₁.val - 1, by omega⟩
  let j' := qShiftDigit 2 m j s_star 1
  rcases zmod2_eq_zero_or_one (qDigit 2 j s_star.val) with hj0 | hj1
  · by_cases hsv : s_star.val < v
    · have hdvdL : 2 ^ (s_star.val + 1) ∣ L := by
        dsimp only [L]
        rw [chenLength_def]
        refine dvd_add (dvd_add (Nat.pow_dvd_pow 2 (by omega))
          (Finset.dvd_sum fun α _ ↦ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 ?_) _))
          (Nat.pow_dvd_pow 2 (by omega))
        have hge_v : v ≤ (π ⟨m - k + α.val, by omega⟩).val := by
          by_contra hlt_v
          have hmem := (hπ2 (by omega) ⟨m - k + α.val, by omega⟩).mpr (by omega)
          have hval : m - k + α.val < v := hmem
          omega
        omega
      exact qShiftDigit_lt_of_dvd (by decide) hjL hj2m s_star
        (Nat.lt_succ_self _) hdvdL 1
    · let B_hi : ℕ := 2 ^ (m - 1) +
        ∑ α : Fin (k - 1), if s_star < π ⟨m - k + α.val, by omega⟩ then
          (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0
      have hB_hi_le_L : B_hi ≤ L := by
        dsimp only [B_hi, L]
        rw [chenLength_def]
        have hsum : (∑ α : Fin (k - 1), if s_star < π ⟨m - k + α.val, by omega⟩ then
            (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) ≤
            ∑ α : Fin (k - 1), (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          split_ifs <;> omega
        exact le_trans (Nat.add_le_add_left hsum _) (Nat.le_add_right _ _)
      have hs_star_lt_m1 : s_star.val < m - 1 := by
        have hs_ne : s_star ≠ ⟨m - 1, by omega⟩ := by
          intro h
          rw [← hπ1.2] at h
          have hv := Fin.mk.inj (π.injective h)
          omega
        have hle : s_star.val ≤ m - 1 := Nat.le_pred_of_lt s_star.isLt
        exact lt_of_le_of_ne hle (fun heq ↦ hs_ne (Fin.ext heq))
      have hdvd_hi : 2 ^ (s_star.val + 1) ∣ B_hi := by
        refine dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Finset.dvd_sum fun α _ ↦ ?_)
        split_ifs with hgt
        · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hgt) _
        · exact dvd_zero _
      by_cases hjB : j < B_hi
      · have hj'_lt := qShiftDigit_lt_of_dvd (by decide) hjB hj2m s_star
          (Nat.lt_succ_self _) hdvd_hi 1
        exact lt_of_lt_of_le hj'_lt hB_hi_le_L
      · exfalso
        have hjB_ge : B_hi ≤ j := not_lt.mp hjB
        have hi2m : i < 2 ^ m := lt_trans hij hj2m
        have hex_diff : ∃ q : ℕ, q < m ∧
            qDigit 2 i q ≠ qDigit 2 j q := by
          by_contra hall
          push Not at hall
          have hij_eq := eq_of_qDigit_eq (q := 2) (by decide) (fun q ↦ by
            by_cases hqm : q < m
            · exact hall q hqm
            · rw [qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hi2m (Nat.pow_le_pow_right (by decide) (by omega))),
                qDigit_eq_zero_of_lt
                (lt_of_lt_of_le hj2m (Nat.pow_le_pow_right (by decide) (by omega)))])
          omega
        let diffSet := (Finset.range m).filter
          (fun q ↦ qDigit 2 i q ≠ qDigit 2 j q)
        have hdiff_ne : diffSet.Nonempty := by
          rcases hex_diff with ⟨q, hqm, hne⟩
          exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hne⟩⟩
        let r := diffSet.max' hdiff_ne
        have hr_mem := Finset.mem_filter.mp (Finset.max'_mem diffSet hdiff_ne)
        have hrm : r < m := Finset.mem_range.mp hr_mem.1
        have hr_ne : qDigit 2 i r ≠ qDigit 2 j r := hr_mem.2
        have hr_above : ∀ q : ℕ, r < q →
            qDigit 2 i q = qDigit 2 j q := by
          intro q hq
          by_cases hqm : q < m
          · by_contra hne
            have hle := Finset.le_max' diffSet q
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqm, hne⟩)
            omega
          · rw [qDigit_eq_zero_of_lt
              (lt_of_lt_of_le hi2m (Nat.pow_le_pow_right (by decide) (by omega))),
              qDigit_eq_zero_of_lt
              (lt_of_lt_of_le hj2m (Nat.pow_le_pow_right (by decide) (by omega)))]
        have hij_r : qDigit 2 i r = 0 ∧
            qDigit 2 j r = 1 := by
          rcases zmod2_eq_zero_or_one (qDigit 2 i r) with hi0 | hi1 <;>
          rcases zmod2_eq_zero_or_one (qDigit 2 j r) with hj0' | hj1'
          · exact absurd (hi0.trans hj0'.symm) hr_ne
          · exact ⟨hi0, hj1'⟩
          · exfalso
            have hidiv : i / 2 ^ (r + 1) = j / 2 ^ (r + 1) := by
              apply eq_of_qDigit_eq (q := 2) (by decide)
              intro q
              rw [qDigit_def, qDigit_def,
                Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]
              simpa [qDigit_def] using hr_above (r + 1 + q) (by omega)
            have hi_decomp := binary_decomp_at_bit i r
            have hj_decomp := binary_decomp_at_bit j r
            have himod1 : (i / 2 ^ r) % 2 = 1 := by
              have hval := congrArg ZMod.val hi1
              rwa [val_qDigit] at hval
            have hjmod0 : (j / 2 ^ r) % 2 = 0 := by
              have hval := congrArg ZMod.val hj0'
              rwa [val_qDigit] at hval
            rw [hidiv, himod1, one_mul] at hi_decomp
            rw [hjmod0, zero_mul, add_zero] at hj_decomp
            have hjrem : j % 2 ^ r < 2 ^ r := Nat.mod_lt j (pow_pos (by decide) r)
            omega
          · exact absurd (hi1.trans hj1'.symm) hr_ne
        have hr_not_top : ∀ α : Fin k, (π ⟨m - k + α.val, by omega⟩).val ≠ r := by
          intro α h
          have hdig := hagree_top α
          rw [h] at hdig
          exact hr_ne hdig
        obtain ⟨t_r, ht_r⟩ := π.surjective ⟨r, hrm⟩
        have ht_r_mk : t_r.val < m - k := by
          by_contra hge
          have hα : t_r.val - (m - k) < k := by omega
          have ht_eq : t_r = ⟨m - k + (t_r.val - (m - k)), by omega⟩ := by
            ext
            dsimp
            omega
          rw [ht_eq] at ht_r
          exact hr_not_top ⟨t_r.val - (m - k), hα⟩ (congrArg Fin.val ht_r)
        have hs₁_le_tr : s₁.val ≤ t_r.val := by
          by_contra hlt
          have hdig := hagree_prev ⟨t_r.val, ht_r_mk⟩ (by dsimp; omega)
          have hπ_eq : (π ⟨t_r.val, by omega⟩).val = r := congrArg Fin.val ht_r
          rw [hπ_eq] at hdig
          exact hr_ne hdig
        have hvr : v ≤ r := by
          by_contra hlt_v
          have hsv_pos : 0 < v := by omega
          have ht_lt_v := (hπ2 hsv_pos t_r).mpr (by rw [ht_r]; exact not_le.mp hlt_v)
          have hs₁_lt_v : (⟨s₁.val - 1, by omega⟩ : Fin m).val < v := by
            change s₁.val - 1 < v
            omega
          have hstar_lt_v := (hπ2 hsv_pos ⟨s₁.val - 1, by omega⟩).mp hs₁_lt_v
          exact hsv hstar_lt_v
        have hr_lt_imp_star : ∀ α : Fin (k - 1),
            r < (π ⟨m - k + α.val, by omega⟩).val →
            s_star < π ⟨m - k + α.val, by omega⟩ := by
          intro α hlt_r
          have htr_eq : π ⟨t_r.val, by omega⟩ = ⟨r, hrm⟩ := by
            have ht_eq : (⟨t_r.val, by omega⟩ : Fin m) = t_r := Fin.ext rfl
            rw [ht_eq, ht_r]
          have hlt_tr : π ⟨t_r.val, by omega⟩ < π ⟨m - k + α.val, by omega⟩ := by
            rw [htr_eq]
            exact Fin.mk_lt_mk.mpr hlt_r
          exact chen_condition3_iter hk π hπ3 α hs₁ hs₁_le_tr ht_r_mk hlt_tr
        let L_hi : ℕ := 2 ^ (m - 1) +
          ∑ α : Fin (k - 1), if r < (π ⟨m - k + α.val, by omega⟩).val then
            (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0
        let L_lo : ℕ := (∑ α : Fin (k - 1), if (π ⟨m - k + α.val, by omega⟩).val < r then
          (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) + 2 ^ v
        have hL_eq : L = L_hi + L_lo := by
          dsimp only [L, L_hi, L_lo]
          rw [chenLength_def]
          have hsum_split : (∑ α : Fin (k - 1),
              (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val) =
              (∑ α : Fin (k - 1), if r < (π ⟨m - k + α.val, by omega⟩).val then
                (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) +
              (∑ α : Fin (k - 1), if (π ⟨m - k + α.val, by omega⟩).val < r then
                (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hne_r : (π ⟨m - k + α.val, by omega⟩).val ≠ r :=
              hr_not_top ⟨α.val, by omega⟩
            by_cases hgt : r < (π ⟨m - k + α.val, by omega⟩).val
            · rw [ite_eq_left hgt, ite_eq_right (by omega), add_zero]
            · rw [ite_eq_right hgt, ite_eq_left (by omega), zero_add]
          omega
        have hj_ge_Lhi : L_hi ≤ j := by
          have hle_B : L_hi ≤ B_hi := by
            dsimp only [L_hi, B_hi]
            have hsum : (∑ α : Fin (k - 1), if r < (π ⟨m - k + α.val, by omega⟩).val then
                (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) ≤
                ∑ α : Fin (k - 1), if s_star < π ⟨m - k + α.val, by omega⟩ then
                  (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0 := by
              refine Finset.sum_le_sum fun α _ ↦ ?_
              by_cases hgt : r < (π ⟨m - k + α.val, by omega⟩).val
              · rw [ite_eq_left hgt, ite_eq_left (hr_lt_imp_star α hgt)]
              · rw [ite_eq_right hgt]
                exact Nat.zero_le _
            exact Nat.add_le_add_left hsum _
          exact le_trans hle_B hjB_ge
        have hr_lt_m1 : r < m - 1 := by
          have hne : r ≠ m - 1 := by
            intro heq
            have htop := hr_not_top ⟨k - 1, by omega⟩
            have hidx : (⟨m - k + (k - 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
              ext
              dsimp
              omega
            rw [hidx, hπ1.2] at htop
            exact htop heq.symm
          omega
        have hdvd_Lhi : 2 ^ (r + 1) ∣ L_hi := by
          refine dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Finset.dvd_sum fun α _ ↦ ?_)
          split_ifs with hgt
          · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hgt) _
          · exact dvd_zero _
        have hj_ge_r : L_hi + 2 ^ r ≤ j := by
          rcases hdvd_Lhi with ⟨Q, hQ⟩
          have hQ' : L_hi = Q * 2 ^ (r + 1) := by rw [hQ, mul_comm]
          have hjdiv_le : Q ≤ j / 2 ^ (r + 1) := by
            refine (Nat.le_div_iff_mul_le (pow_pos (by decide) (r + 1))).mpr ?_
            rw [← hQ']
            exact hj_ge_Lhi
          have hmul_le : Q * 2 ^ (r + 1) ≤ (j / 2 ^ (r + 1)) * 2 ^ (r + 1) :=
            Nat.mul_le_mul_right _ hjdiv_le
          have hjmod1 : (j / 2 ^ r) % 2 = 1 := by
            have hval := congrArg ZMod.val hij_r.2
            rwa [val_qDigit] at hval
          have hj_decomp := binary_decomp_at_bit j r
          rw [hjmod1, one_mul] at hj_decomp
          rw [hQ']
          omega
        have hL_lo_le : L_lo ≤ 2 ^ r := by
          let S_lo := (Finset.univ : Finset (Fin (k - 1))).filter
            (fun α ↦ (π ⟨m - k + α.val, by omega⟩).val < r)
          have h1 : (∑ α : Fin (k - 1), if (π ⟨m - k + α.val, by omega⟩).val < r then
              (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) ≤
              ∑ α ∈ S_lo, 2 ^ (π ⟨m - k + α.val, by omega⟩).val := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum fun α _ ↦ ?_
            have ha1 : (a α).val ≤ 1 := Nat.le_pred_of_lt (a α).isLt
            simpa using Nat.mul_le_mul_right (2 ^ (π ⟨m - k + α.val, by omega⟩).val) ha1
          let g_lo : Fin (k - 1) ↪ ℕ :=
            ⟨fun α ↦ (π ⟨m - k + α.val, by omega⟩).val, fun α₁ α₂ heq ↦ by
              have hv := Fin.mk.inj (π.injective (Fin.ext heq))
              exact Fin.ext (by omega)⟩
          have himg : S_lo.map g_lo ⊆ Finset.Ico v r := by
            intro s hs
            rw [Finset.mem_map] at hs
            rcases hs with ⟨α, hα, rfl⟩
            rw [Finset.mem_filter] at hα
            rw [Finset.mem_Ico]
            refine ⟨?_, hα.2⟩
            by_contra hlt_v
            have hsv_pos : 0 < v := by omega
            have hmem := (hπ2 hsv_pos ⟨m - k + α.val, by omega⟩).mpr (not_le.mp hlt_v)
            have hval : m - k + α.val < v := hmem
            omega
          have h2 : (∑ α ∈ S_lo, 2 ^ (π ⟨m - k + α.val, by omega⟩).val) ≤
              ∑ s ∈ Finset.Ico v r, 2 ^ s := by
            have hmap : (∑ α ∈ S_lo, 2 ^ (π ⟨m - k + α.val, by omega⟩).val) =
                ∑ s ∈ S_lo.map g_lo, 2 ^ s := by
              rw [Finset.sum_map]
              rfl
            rw [hmap]
            exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ Nat.zero_le _)
          have hgeom := sum_pow_two_Ico_add hvr
          have hle_sum : (∑ α : Fin (k - 1), if (π ⟨m - k + α.val, by omega⟩).val < r then
              (a α).val * 2 ^ (π ⟨m - k + α.val, by omega⟩).val else 0) + 2 ^ v ≤
              (∑ s ∈ Finset.Ico v r, 2 ^ s) + 2 ^ v :=
            Nat.add_le_add_right (le_trans h1 h2) _
          dsimp only [L_lo]
          exact hgeom ▸ hle_sum
        omega
  · have hj'_eq : j' = j - 2 ^ s_star.val := by
      have hint := qShiftDigit_eq_add_int hj2m s_star 1
      rw [hj1] at hint
      have h10 : ((1 + 1 : ZMod 2).val : ℤ) - ((1 : ZMod 2).val : ℤ) = -1 := by decide
      rw [h10, neg_one_mul] at hint
      omega
    have hpow_pos : 0 < 2 ^ s_star.val := pow_pos (by decide) _
    change j' < L
    rw [hj'_eq]
    omega

end ChenLength

end Papers.arxiv_2308_04676
