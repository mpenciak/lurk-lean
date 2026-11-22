module

public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar
public import LurkProofs.ReferenceField

/-!
# Primality of the Pasta field moduli `Pasta.p` and `Pasta.q`

Kernel-checked Lucas/Pratt primality certificates for both Pasta prime moduli
(`Lurk.Pasta.p` and `Lurk.Pasta.q`, from `Lurk/Field/Reference.lean`), built on Mathlib's
`lucas_primality` and `reduce_mod_char` + `norm_num` (no `native_decide`, no `sorry`,
standard Lean axioms only).

Exported instances:
* `Pasta.p_prime_fact : Fact (Nat.Prime Pasta.p)`
* `Pasta.q_prime_fact : Fact (Nat.Prime Pasta.q)`
* `Pasta.two_lt_p_fact : Fact (2 < Pasta.p)`
* `Pasta.two_lt_q_fact : Fact (2 < Pasta.q)`

Together with `Fp.instFieldModel` from `LurkProofs.ReferenceField`, these synthesize
`FieldModel Pasta.PallasScalar` and `FieldModel Pasta.VestaScalar` automatically, with
underlying `PrimeField` instances definitionally equal (`rfl`) to the runtime instances.
-/

@[expose] public section

namespace Lurk.Pasta

section LucasCertificate

private theorem prime_dvd_factor_list {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List (ℕ × ℕ)},
      (∀ x ∈ fs, x.1.Prime) →
      q ∣ (fs.map fun x => x.1 ^ x.2).prod →
      ∃ x ∈ fs, q = x.1
  | [], _, hdvd => by
      simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at hdvd
      exact absurd hdvd hq.ne_one
  | x :: xs, hprimes, hdvd => by
      simp only [List.map_cons, List.prod_cons] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · have hq_dvd_x : q ∣ x.1 := hq.dvd_of_dvd_pow h1
        have hx_prime : x.1.Prime := hprimes x (List.mem_cons_self ..)
        exact ⟨x, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hx_prime).mp hq_dvd_x⟩
      · obtain ⟨y, hy, hqy⟩ := prime_dvd_factor_list hq
          (fun z hz => hprimes z (List.mem_cons_of_mem _ hz)) h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hqy⟩

/-- Lucas/Pratt certificate step: given a factorization `p - 1 = ∏ (q_i ^ e_i)` into known primes
and a primitive root witness `a : ZMod p` satisfying `a ^ (p - 1) = 1` and
`a ^ ((p - 1) / q_i) ≠ 1` for every prime factor `q_i`, conclude `p.Prime`. -/
private theorem lucas_cert (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprimes : ∀ x ∈ fs, x.1.Prime)
    (hfermat : a ^ (p - 1) = 1)
    (horders : ∀ x ∈ fs, a ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p a hfermat ?_
  intro q hq hdvd
  rw [hprod] at hdvd
  obtain ⟨x, hx, rfl⟩ := prime_dvd_factor_list hq hprimes hdvd
  exact horders x hx

/-- Tactic helper to discharge a `lucas_cert` goal once factor primality proofs are supplied. -/
local macro "prove_lucas" p:term "," a:term "," fs:term "," hprimes:term : tactic =>
  `(tactic| (
    refine lucas_cert $p $a $fs (by norm_num) $hprimes (by reduce_mod_char) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
    all_goals (reduce_mod_char; decide)))

/-! ### Prime factor certificate tree for `Pasta.p` -/

private theorem prime_149503 : Nat.Prime 149503 := by
  prove_lucas 149503, 3, [(2, 1), (3, 1), (24917, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_897019 : Nat.Prime 897019 := by
  prove_lucas 897019, 2, [(2, 1), (3, 1), (149503, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, prime_149503⟩)

private theorem prime_417677162933 : Nat.Prime 417677162933 := by
  prove_lucas 417677162933, 2, [(2, 2), (59, 1), (1973, 1), (897019, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, prime_897019⟩)

private theorem prime_539204044132271846773 : Nat.Prime 539204044132271846773 := by
  prove_lucas 539204044132271846773, 5,
    [(2, 2), (3, 5), (89, 1), (14923, 1), (417677162933, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_417677162933⟩)

private theorem prime_115603 : Nat.Prime 115603 := by
  prove_lucas 115603, 2, [(2, 1), (3, 1), (19267, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_1197907 : Nat.Prime 1197907 := by
  prove_lucas 1197907, 3, [(2, 1), (3, 1), (53, 1), (3767, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_6942563 : Nat.Prime 6942563 := by
  prove_lucas 6942563, 2, [(2, 1), (11, 1), (17, 1), (19, 1), (977, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_41655379 : Nat.Prime 41655379 := by
  prove_lucas 41655379, 2, [(2, 1), (3, 1), (6942563, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, prime_6942563⟩)

private theorem prime_22160661629 : Nat.Prime 22160661629 := by
  prove_lucas 22160661629, 3, [(2, 2), (7, 1), (19, 1), (41655379, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, prime_41655379⟩)

private theorem prime_413527 : Nat.Prime 413527 := by
  prove_lucas 413527, 3, [(2, 1), (3, 1), (41, 3)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_772231 : Nat.Prime 772231 := by
  prove_lucas 772231, 6, [(2, 1), (3, 1), (5, 1), (25741, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_325086459374267 : Nat.Prime 325086459374267 := by
  prove_lucas 325086459374267, 2, [(2, 1), (509, 1), (413527, 1), (772231, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, prime_413527, prime_772231⟩)

private theorem prime_8999194758858563409123804352480028797519453 :
    Nat.Prime 8999194758858563409123804352480028797519453 := by
  prove_lucas 8999194758858563409123804352480028797519453, 2,
    [(2, 2), (3, 4), (11, 1), (2531, 1), (115603, 1), (1197907, 1),
      (22160661629, 1), (325086459374267, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        prime_115603, prime_1197907, prime_22160661629, prime_325086459374267⟩)

/-- Primality of the Pallas base / Vesta scalar modulus `Pasta.p`. -/
theorem p_prime : Nat.Prime Pasta.p := by
  unfold Pasta.p
  prove_lucas 28948022309329048855892746252171976963363056481941560715954676764349967630337, 5,
    [(2, 32), (3, 1), (463, 1), (539204044132271846773, 1),
      (8999194758858563409123804352480028797519453, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num,
        prime_539204044132271846773,
        prime_8999194758858563409123804352480028797519453⟩)

/-! ### Prime factor certificate tree for `Pasta.q` -/

private theorem prime_68477 : Nat.Prime 68477 := by
  prove_lucas 68477, 2, [(2, 2), (17, 1), (19, 1), (53, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_958679 : Nat.Prime 958679 := by
  prove_lucas 958679, 7, [(2, 1), (7, 1), (68477, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, prime_68477⟩)

private theorem prime_4129989133 : Nat.Prime 4129989133 := by
  prove_lucas 4129989133, 5, [(2, 2), (3, 1), (359, 1), (958679, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, prime_958679⟩)

private theorem prime_125803 : Nat.Prime 125803 := by
  prove_lucas 125803, 3, [(2, 1), (3, 2), (29, 1), (241, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_2012849 : Nat.Prime 2012849 := by
  prove_lucas 2012849, 3, [(2, 4), (125803, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, prime_125803⟩)

private theorem prime_4025699 : Nat.Prime 4025699 := by
  prove_lucas 4025699, 2, [(2, 1), (2012849, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, prime_2012849⟩)

private theorem prime_80513981 : Nat.Prime 80513981 := by
  prove_lucas 80513981, 2, [(2, 2), (5, 1), (4025699, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, prime_4025699⟩)

private theorem prime_5247740253619 : Nat.Prime 5247740253619 := by
  prove_lucas 5247740253619, 2, [(2, 1), (3, 3), (17, 1), (71, 1), (80513981, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_80513981⟩)

private theorem prime_1690502597179744445941507 : Nat.Prime 1690502597179744445941507 := by
  prove_lucas 1690502597179744445941507, 2,
    [(2, 1), (3, 1), (13, 1), (4129989133, 1), (5247740253619, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, prime_4129989133, prime_5247740253619⟩)

private theorem prime_294793 : Nat.Prime 294793 := by
  prove_lucas 294793, 10, [(2, 3), (3, 1), (71, 1), (173, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_4229279 : Nat.Prime 4229279 := by
  prove_lucas 4229279, 13, [(2, 1), (827, 1), (2557, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_5701177 : Nat.Prime 5701177 := by
  prove_lucas 5701177, 7, [(2, 3), (3, 2), (13, 1), (6091, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_399082391 : Nat.Prime 399082391 := by
  prove_lucas 399082391, 7, [(2, 1), (5, 1), (7, 1), (5701177, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, prime_5701177⟩)

private theorem prime_5239247429827 : Nat.Prime 5239247429827 := by
  prove_lucas 5239247429827, 2, [(2, 1), (3, 2), (757, 1), (12149, 1), (31649, 1)],
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)

private theorem prime_10427374428728808478656897599072717 :
    Nat.Prime 10427374428728808478656897599072717 := by
  prove_lucas 10427374428728808478656897599072717, 2,
    [(2, 2), (294793, 1), (4229279, 1), (399082391, 1), (5239247429827, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, prime_294793, prime_4229279, prime_399082391, prime_5239247429827⟩)

/-- Primality of the Vesta base / Pallas scalar modulus `Pasta.q`. -/
theorem q_prime : Nat.Prime Pasta.q := by
  unfold Pasta.q
  prove_lucas 28948022309329048855892746252171976963363056481941647379679742748393362948097, 5,
    [(2, 32), (3, 2), (1709, 1), (24859, 1),
      (1690502597179744445941507, 1),
      (10427374428728808478656897599072717, 1)],
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        prime_1690502597179744445941507,
        prime_10427374428728808478656897599072717⟩)

end LucasCertificate

/-! ## Exported `Fact` instances and `FieldModel` verification -/

instance p_prime_fact : Fact (Nat.Prime Pasta.p) := ⟨p_prime⟩
instance q_prime_fact : Fact (Nat.Prime Pasta.q) := ⟨q_prime⟩
instance two_lt_p_fact : Fact (2 < Pasta.p) := ⟨by decide⟩
instance two_lt_q_fact : Fact (2 < Pasta.q) := ⟨by decide⟩

/-- `FieldModel Pasta.PallasScalar` synthesizes cleanly and its induced `PrimeField` is
definitionally equal to the runtime `PrimeField Pasta.PallasScalar` instance. -/
theorem pallasScalar_primeField_eq_runtime :
    Fp.fieldModelToPrimeField Pasta.PallasScalar = (inferInstance : PrimeField Pasta.PallasScalar) :=
  rfl

/-- `FieldModel Pasta.VestaScalar` synthesizes cleanly and its induced `PrimeField` is
definitionally equal to the runtime `PrimeField Pasta.VestaScalar` instance. -/
theorem vestaScalar_primeField_eq_runtime :
    Fp.fieldModelToPrimeField Pasta.VestaScalar = (inferInstance : PrimeField Pasta.VestaScalar) :=
  rfl

end Lurk.Pasta
