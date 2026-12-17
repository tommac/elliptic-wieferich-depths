module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Arithmetic of full frames in arbitrary congruence lattices. Every coordinate
bound is explicit, and no analytic distribution hypotheses enter here.
-/
@[expose] public section
namespace FrameLaw
open Matrix

variable {r n B k : ℕ}
abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def Small (B : ℕ) (v : Vec r) := ∀ i, |v i| ≤ (B : ℤ)
def Short (B : ℕ) (M : Mat r) := ∀ i j, |M i j| ≤ (B : ℤ)
def Kills (φ : Vec r →+ ZMod n) (M : Mat r) := ∀ v, φ (M *ᵥ v) = 0

theorem kills_of_columns (φ : Vec r →+ ZMod n) (M : Mat r)
    (h : ∀ j, φ (M.col j) = 0) : Kills φ M := by
  intro v
  have hmul : M *ᵥ v = ∑ j, v j • M.col j := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm]
  rw [hmul, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h, smul_zero]

theorem det_dvd (φ : Vec r →+ ZMod n) (onto : Function.Surjective φ)
    (M : Mat r) (h : Kills φ M) : n ∣ M.det.natAbs := by
  obtain ⟨x, hx⟩ := onto 1
  have H := h (M.adjugate *ᵥ x)
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_zsmul,
    hx, zsmul_eq_mul, mul_one] at H
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H))

/-- Reduce a preimage using adjugate remainders. No basis of the
congruence lattice is required. -/
theorem short_lift (φ : Vec r →+ ZMod n) (onto : Function.Surjective φ)
    (M : Mat r) (h : Kills φ M) (hn : M.det ≠ 0) (hb : Short B M)
    (a : ZMod n) : ∃ y : Vec r, φ y = a ∧ Small (r * B) y := by
  obtain ⟨x, hx⟩ := onto a
  let z := M.adjugate *ᵥ x
  let q : Vec r := fun i => z i / M.det
  let w : Vec r := fun i => z i % M.det
  let y := x - M *ᵥ q
  refine ⟨y, by simp [y, h q, hx], ?_⟩
  have hw : w = z - M.det • q := by
    ext j
    simp [w, q, Int.emod_def]
  have hid : M *ᵥ w = M.det • y := by
    rw [hw, mulVec_sub, mulVec_smul]
    dsimp only [z, y]
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_sub]
  intro i
  have hi : |M.det| * |y i| ≤ |M.det| * ↑(r * B) := by
    calc
      _ = |(M *ᵥ w) i| := by rw [hid, Pi.smul_apply, smul_eq_mul, abs_mul]
      _ = |∑ j, M i j * w j| := rfl
      _ ≤ ∑ j, |M i j * w j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, (B : ℤ) * |M.det| := by
        apply Finset.sum_le_sum
        intro j _
        have hwj : |w j| ≤ |M.det| := by
          rw [abs_of_nonneg (Int.emod_nonneg (z j) hn)]
          exact (Int.emod_lt_abs _ hn).le
        rw [abs_mul]
        exact mul_le_mul (hb i j) hwj (abs_nonneg _) (Int.natCast_nonneg _)
      _ = _ := by simp; ring
  exact le_of_mul_le_mul_left hi (abs_pos.mpr hn)

/-- Bound a finite collection of distinct short kernel vectors by
injecting all its translates into one larger box. -/
theorem box_bound [NeZero n] (φ : Vec r →+ ZMod n) (onto : Function.Surjective φ)
    (M : Mat r) (h : Kills φ M) (hn : M.det ≠ 0) (hb : Short B M)
    (S : Finset (Vec r)) (hs : ∀ v ∈ S, Small B v ∧ φ v = 0) :
    n * S.card ≤ (2 * ((r + 1) * B) + 1) ^ r := by
  choose lift hl hsml using short_lift φ onto M h hn hb
  let L : ℕ := (r + 1) * B
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let F : ZMod n × ↥S → (Fin r → ↥I) := fun u i =>
    ⟨(lift u.1 + u.2.val) i, by
      apply Finset.mem_Icc.mpr
      apply abs_le.mp
      rw [Pi.add_apply]
      refine (abs_add_le _ _).trans ?_
      have le := add_le_add (hsml u.1 i) ((hs _ u.2.property).1 i)
      rw [show L = r * B + B by dsimp [L]; ring, Nat.cast_add]
      exact le⟩
  have hi : Function.Injective F := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    have eq : lift a + x.val = lift b + y.val :=
      funext fun i => congrArg Subtype.val (congrFun he i)
    have e := congrArg φ eq
    rw [map_add, map_add, hl, hl, (hs _ x.property).2, (hs _ y.property).2,
        add_zero, add_zero] at e
    subst b
    have : x = y := Subtype.ext (add_left_cancel eq)
    rw [this]
  have hc := Fintype.card_le_of_injective F hi
  have hI : I.card = 2 * L + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  rw [Fintype.card_prod, ZMod.card, Fintype.card_coe, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, hI] at hc
  exact hc


theorem prod_divides {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (x : ℕ) (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j))
    (hd : ∀ i ∈ s, q i ∣ x) : (∏ i ∈ s, q i) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ht : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have ham := Finset.mem_insert_self a s
    have hcop : Nat.Coprime (q a) (∏ i ∈ s, q i) :=
      Nat.Coprime.prod_right fun i hi => hc a ham i (ht i hi)
        (by intro e; exact ha (e.symm ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a ham)
      (ih (fun i hi j hj => hc i (ht i hi) j (ht j hj)) fun i hi => hd i (ht i hi))

/-- Product bound for any finite list of pairwise coprime local tests. -/
theorem simultaneous_index {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (φ : (i : ι) → Vec r →+ ZMod (q i)) (M : Mat r) (hn : M.det ≠ 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j))
    (onto : ∀ i ∈ s, Function.Surjective (φ i))
    (hz : ∀ i ∈ s, ∀ j, φ i (M.col j) = 0) :
    (∏ i ∈ s, q i) ∣ M.det.natAbs ∧ (∏ i ∈ s, q i) ≤ M.det.natAbs := by
  have h := prod_divides s q M.det.natAbs hc fun i hi =>
    det_dvd (φ i) (onto i hi) M (kills_of_columns _ M (hz i hi))
  exact ⟨h, Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h⟩

/-- Uniform, effective bound for k-tuples in a kernel that contains
a nonsingular r-frame in the box. The frame can be drawn from any tuple. -/
theorem tuple_bound [NeZero n] (φ : Vec r →+ ZMod n) (onto : Function.Surjective φ)
    (S : Finset (Fin k → Vec r))
    (hs : ∀ u ∈ S, ∀ j, Small B (u j) ∧ φ (u j) = 0)
    (spans : ∀ u ∈ S, ∃ M : Mat r, M.det ≠ 0 ∧ Short B M ∧ Kills φ M) :
    n ^ k * S.card ≤ (2 * ((r + 1) * B) + 1) ^ (r * k) := by
  classical
  by_cases e : S = ∅
  · simp [e]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr e
  obtain ⟨M, hn, hb, h⟩ := spans u hu
  let T : Finset (Vec r) := S.biUnion fun v => Finset.univ.image v
  have ht : ∀ v ∈ T, Small B v ∧ φ v = 0 := by
    intro v hv
    obtain ⟨w, hw, hw'⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw'
    exact hs w hw j
  have hc := box_bound φ onto M h hn hb T ht
  let embed : ↥S → Fin k → ↥T := fun v j =>
    ⟨v.val j, Finset.mem_biUnion.mpr ⟨v.val, v.property, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩
  have hinj : Function.Injective embed := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have hx := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hx
  rw [pow_mul]
  refine (Nat.mul_le_mul_left _ hx).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hc k

end FrameLaw
