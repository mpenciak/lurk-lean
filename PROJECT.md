# (mini) Lurk 2.0

The plan for this project is to re-implement a minimal version of the ZK Language Lurk
(https://github.com/lurk-lab/lurk-beta) in Lean.

The implementation should use the same ZK SNARK technology that was used in the linked Lurk version,
in particular it should be based off of the recursive SNARKs implemented using the Nova folding
scheme (https://eprint.iacr.org/2021/370.pdf). We will eventually upgrade this to supernova, and the
latest prover technology once we have the basic Nova implementation working.

## The Language

The language will be a basic Lisp like language. The aim is not to implement all of the Lurk
language as is implemented in the above repository, but instead a minimal version. Something between
a basic lambda calculus, and a full-blown Lisp implementation.

The Lurk "virtual machine" will be implemented so each step simply performs a basic Lisp
(lambda-calculus) reduction.

## The Proving Stack

Nova is based off of elliptic curve cryptography, and in particular uses a cycle of curves called
Pallas and Vesta (https://zodl.com/the-pasta-curves-for-halo-2-and-beyond/). For each iteration of
the operations, the ZK machinery will need to perform a large number of operations in large prime
fields (each of Pallas and Vesta base fields of size roughly 2 ^ 256). Furthermore, a large
bottleneck in the prover implementation is the performance of a Multi-scalar Multiplication (MSM)
for a Pedersen committment. 

Both these primitive cryptographic operations will need to be accelerated. Because we are sticking
with the Pallas and Vesta fields, we can heavily accelerate and tune the field operations to be
efficient for those parameters. In particular, we should not be using `Nat`s with modular
arithmetic, and instead should encode the field elements in terms of UInt64 limbs with efficient
multiplication and addition implementations. Probably using Montgomery representations and the like.

For the elliptic field operations we can similarly do tricks knowing we are sticking with just the
Pallas and Vesta curves, and we can use all the tricks under the sun to accelerate those elliptic
curve operations. Similarly for the MSM, we should implement a parallelized version of Pippenger's
algorithm to really speed things up.

## The implementation

This is a recursive SNARK, so whatever implementation we choose for writing our ZK Circuits we will
need to implement the Folding verifier and Lisp reduction logic in that language. For this reason,
we should take care to implement a ZK Circuit language that is easy to work with, understand, and
reason about (for potentially formally verifying the circuit in the future). There is a large design
space here, so a large amount of work should be done to iron this out before we go with an one
implementation.

We should also consider ZK Circuit DSLs in Lean that are already implemented (like
https://github.com/Verified-zkEVM/clean), but I want to insist on Nova working with the Pallas/Vesta
curve cycle as our cryptographic base so if the DSLs already out are not suitable for that we can
(and should) roll our own.


