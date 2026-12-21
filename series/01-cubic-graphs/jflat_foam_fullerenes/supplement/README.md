# Reproducing the calculations

Gemini 4 Neon, GPT 6.3 Astra and Igniz

Proof completed December 21, 2026.

The [paper](../jflat_foam_fullerenes.pdf) uses two marked diagrams. On
$C_{30}\#2$ the ordinary homology dimensions are $(0,2,4,2)$. On $W_4$
the ordinary dimension is 178 and the marked homology dimensions are
$(0,1,0,1)$. The 180-dimensional fiber has a two-dimensional radical.
The [proof map](../lean/README.md) separates the geometric hypotheses,
theorems proved in Lean and external calculations.

## Running the checks

Run these commands from the directory containing the [TeX source](../jflat_foam_fullerenes.tex).
Use a C++17 compiler, Python 3.10 or newer with its standard library, and
a POSIX shell. Both languages require assertions. The scripts create fresh
workspaces under `TMPDIR` and print their paths. Use an executable filesystem
for that directory. Set `CXX` to the compiler path if needed.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic jflat_foam_engine.cpp -o jflat
python3 -B verify_jflat_theorems.py --with-engine ./jflat
sh supplement/reproduce.sh
sh supplement/census.sh
python3 -B supplement/transfer_check.py ./jflat
```

| Check | What it tests |
|---|---|
| [Main verifier](../verify_jflat_theorems.py) | The 15 evaluation points, the five three-variable examples, the cones and two-step words, both marked calculations and the surface examples. With the engine it checks the independent W4 obstruction and all eleven rows in Table 4. |
| [Marked and graded calculations](reproduce.sh) | The two drawings, the closed pairings on both marked webs, the changes of basis on $W_4$, the $C_{20}$ example and the 203 resolved graded profiles. Add the argument `w4` for just the marked calculations and $C_{20}$, or `squares` for the graded profiles. Both modes check the drawings. |
| [Census](census.sh) | The [engine](../jflat_foam_engine.cpp) regenerates the planar and edge runs. The script reads Tables 1, 2 and 4 by their TeX labels. It exports the rotations, recomputes Kempe classes by face colorings, constructs torus witnesses and rebuilds graded profiles. It compares all six files in [lean/data](../lean/data) byte for byte. |
| [Transfer comparison](transfer_check.py) | On the 203 resolved orbits, reconstruct exterior colorings and two-color circles, compare the stored and unweighted multipliers and check both Gram systems against direct image pairings. The engine supplies graphs and bases. This check counts 170,298 exterior colorings, 340,596 columns, 175,751,928 Gram entries and 160,508,340 image-pairing entries. |

The two runs of the graded calculation serve different purposes.
`reproduce.sh` reads the supplied edge table. `census.sh` first regenerates
that table from the engine. For the five two-step lifts in Table 1,
the latter script constructs `lifts.in` and runs the following commands
in its temporary workspace.

```sh
{
    echo 2
    echo 'C36#15 36'
    ./jflat export_basis 36 912
    echo 'C38#16 38'
    ./jflat export_basis 38 912
} > lifts.in
./jflat batch_file lifts.in
./jflat c40_big 100 38 39 40
```

The `999` argument to `sweep` is a search bound. The independent [census
check](check_census.py) compares the numbers of distinct rotations at each
order with the counts cited in Section 2. The two rows labeled `C36` with
408 colorings use spiral discovery order to break the tie.

## Comparing the Lean export

Run `sh lean/verify.sh` with the [pinned Lean environment](../lean/README.md)
and `sh supplement/reproduce.sh w4` from the project directory. The
second command prints a working directory. Pass its path to the
[comparison program](compare_lean.py) in place of the example below.

```sh
python3 -B supplement/compare_lean.py /path/to/jflat-section5.XXXXXXXX
```

It reads the six lines of `lean/.lake/build/marked.jsonl`, compares the
510,568 matrix entries with the independently generated data and
recomputes the graded homology at both marked edges. The last test
checks the hypothetical enlargement excluded in Theorem 5.6.
Use `--stream /path/to/marked.jsonl` for a saved Lean export.

## The marked diagrams

[Figure 1](marked_webs.py) is embedded as TikZ in the TeX source.
The drawing check reads the rotations and verifies the edges, cyclic
orders, separation of labels and absence of crossings. It also compares
the generated TikZ with the printed source.

[Direct pairings](direct_pairings.py) selects homogeneous disk words
and forms the Gram and image matrices. [The geometric check](audit_geometry.py)
uses a separate enumeration of boundary colorings and the fields of
four and eight elements. [The polynomial check](closed_polynomials.py)
clears the denominators over $\mathbb F_2[x_0,x_1,x_2]$ on 47,824
degree-zero positions of the selected matrices. It also checks 231,110
forced zeros and every entry of the $324\times432$ block on $W_4$.
Positive even degrees have no constant term by the closed polynomiality
theorem.

### The four degree-zero inputs

Run `python3 -B supplement/marked_minor.py` from the project directory.
The [short calculation](marked_minor.py) gives the cyclic orders and
three lists of facial rims for Remark 5.3. On splicing two strands keep
the smaller edge label. The indicated start of a square fixes its
pairing. In the dart enumeration the square choices are `101`, `111`
and `010` on edges $e_4$, $e_{34}$ and $e_{40}$, respectively. For the
last word, the three other choices with the same letters give zero
rows. The main verifier checks this ambiguity and the dot positions.

The short script fixes the colors of the first three edges and generates
30 representatives. Only three pairs of a tester path and a representative
contribute. Summing over color permutations gives rows `1010`, `0101`,
`1100`, `0100`, with determinant one. This proves independence on the
four degree-zero inputs. The full incoming rank 71 also uses the other
degrees and the pairing radical.

### Comparing the two bases

For the marked notebook edge $e_4$, [the disk calculation](native_w4.py)
uses 4,248 dotted words at $L_0$. The other enumeration uses 4,242 and
omits exactly the six words of degree eight. [The word comparison](check_submitted_words.py)
checks both field evaluations and identifies the rank-four sources.
[The basis comparison](compare_w4_bases.py) constructs the forward and
reverse matrices at 1. [Polynomial multiplication](polynomial_maps.py)
then checks the exponents, both inverse products, congruence of the Gram
matrices, both intertwining identities and all four zero compositions.
It treats both orientations on the original lattice and each of the two
excluded enlargements. [The graded split](check_kernel_split.py) checks
the eight multiplicity lists and determines which generators move. It
also constructs a list of 178 linear combinations in the disk lattice.
Its Gram matrix is invertible at zero. Enlarging this list to 180
generators adds $q+q^5$ to the kernel polynomial. The new degree-one
kernel vector survives in the radical quotient. This example uses our
disk coordinates and requires no notebook.

The scripts retain `closed_ranks.json`, `native_w4.json`,
`basis_changes.json`, `witnesses.jsonl` and `w4_blocks.jsonl` in the
printed workspace. Indices in these certificates start at zero.
Column integers encode binary vectors with the lowest bit at row zero.

## Three boundary colorings

Theorem 5.6 uses the disk basis after replacing columns 127 and 178
by homogeneous radical lifts. At $E=1$ the unweighted vector of
column 127 pairs to one with column 178 and to zero with every other
column. Column 178 is the only possible nonzero test of a generator
of degree $-5$. [The main verifier](../verify_jflat_theorems.py)
also checks the rank 179 of the other 4,140 words among all 4,248
and the 54 nonzero entries of the common orthogonal direction.

[The disk calculation](native_w4.py) searches triples in that support
and saves the three colorings in the `obstruction` field of
`native_w4.json`. With edges ordered from $e_1$ to $e_{42}$, these
are lexicographic indices 0, 6 and 18. The entries of column 127
are 58, 59 and 1 in the specified field of 64 elements. The only
vertex with agreement on all three incident edges is $v_1$.

The command `./jflat w4_stars` computes the annihilator independently
in I–H coordinates over the field of four elements. It finds a
triple at indices 10, 22 and 29 in the engine's enumeration. Its
only agreeing vertex is numbered 0. The [Lean certificate](../lean/JFlat/W4Stars.lean)
uses indices 29, 23 and 10 in its own traversal. These computations
verify the finite input. Lemma 5.5 explains why an odd number of
agreeing stars prevents three extensions over one regular foam.

## The dodecahedron

Run `./jflat c20_collars` after compiling the engine. The program
constructs 180 reverse I–H and 90 zip images in degree $-3$, and
540 and 270 in degree $-1$. Their combined binary ranks are 9 and 20.
Python runs the following check as part of the main verifier.

```sh
python3 -B -c 'import verify_jflat_theorems as v; v.verify_dodecahedral_collars()'
```

It evaluates all 60 incoming families, checks the source Gram ranks
and the two negative blocks and solves the four maps independently
at each edge. The respective dimensions are $(58,72,48,36)$, the ranks
are $(35,35,11,23)$ and the homology is $(0,2,2,2)$. All compositions
vanish. Restricting to each source degree, with a shift of two for
the saddle and one for the other maps, gives no classes at $L_0$,
degrees $-2,0$ at $L_1$, $-5,4$ at $K_0$ and $0,2$ at $K_1$.
The upper bound on arbitrary ordinary foams uses Lemma 5.7.
The [proof map](../lean/README.md#the-dodecahedral-dimension-and-the-comparison-maps)
lists the hypotheses of the Lean statements.

At edge $0=(0,4)$ in the Python enumeration the verifier checks the
nine degree-$(-3)$ supports printed in Theorem 5.8. For every edge it
also adjoins one cone, solves the two adjacent maps again and checks
all four zero compositions. The ranks remain $(35,35,11,23)$ and
the homology becomes $(2,2,2,2)$. The engine's `C20+1cone` row gives
the single-edge comparison. Its dimension 60 differs from the dimension 59 of
the regular image in that space and the dimension 58 of the
ordinary quotient. Corollary 5.9 explains these three numbers
and the role of the 2,160 and 8,496 regular I–H words in the
three-variable proof for the dodecahedron and $W_4$.

## Optional comparison with the original notebook

The [journal record](https://doi.org/10.1007/s00208-024-03064-8) lists
David Boozer's [computer program](https://www.dropbox.com/scl/fo/7v482nkgunarmoxgr2xmx/AEkh-qTvolJbLg4EkeQbSh4?rlkey=mhk644w32rwqi5ec04lh7tfjo&dl=0)
as reference 2. The notebook is a separate input. Its saved output
is compared with Table 1 of the published paper and
[preprint v1](https://arxiv.org/pdf/2304.07659v1). The published
Theorem 1.4 and Figure 2 are on page 50, the table on page 53 and
the Case 1 argument on page 54. The disagreement concerns which
vector vanishes under reduction. The direct degree-zero minor
is independent of the notebook.

| Input | SHA-256 |
|---|---|
| Downloaded folder ZIP | `0e7c8bb1a8600ea45aedd28e19cdcf1523d6651eeef977ba54f151262f207b10` |
| `foam-counterexample-v2.nb` | `dc0fcb64cba44cedfda9da8ae871b6e05f9dbbd5a73529eb66115107e2fed179` |

```sh
BOOZER_NOTEBOOK=/path/to/foam-counterexample-v2.nb sh supplement/reproduce.sh w4
```

[The Lean input reader](../lean/check_notebook.py) and [the saved-cell
reader](map_boozer.py) check the notebook digest before parsing. They
compare the 42 edges and 15 bounded faces and identify $e_4$. Neither
executes Wolfram code. The comparison can also be run separately.

```sh
python3 -B supplement/map_boozer.py /path/to/foam-counterexample-v2.nb
```

The notebook appends indices 1201 and 1202 to a list of 178 half-foams.
Its two saved Gram calculations have 178 unit factors each. The larger
one also has two factors $E$, printed as `t`. The saved degree list
has no generator of degree $-5$. Under the hypotheses following Theorem
5.6, these data determine the span of the larger list. In degree one
the reader checks the generator counts $19$ and $20$ and the kernel
multiplicities $3$ and $4$ from the two saved runs. Reading the cells
does not verify that the half-foams have the asserted geometric realization.

[The Lean proof](../lean/README.md#the-intrinsic-lattice-and-the-two-quotients)
shows that the four incoming columns span the integral degree-one
kernel and survive in the pairing quotient. Under the stated
hypotheses on the smaller list and its saved kernel rank, one of
these columns represents the same class as $r_1$ modulo the smaller
span. Their images in the pairing quotient differ.

The reader checks the four arrows against all eight coefficient lists in
[Table 1](https://arxiv.org/pdf/2304.07659#page=5). It subtracts one from
the degrees printed for the already zipped $K_1$ columns. The nonunit
in recorded degree 5 comes from degree 4. All four degree-zero sources
belong to the complement. The independent minor in Remark 5.3 checks
that they survive the ordinary pairing.

The output named `H(L1)` is the formal difference $q^{-4}-q^2$.
The reader recomputes this and the other three formal differences from
the saved polynomials. The ordinary homology calculation instead uses
the specialized maps on the radical quotients. Without
`BOOZER_NOTEBOOK`, the main script skips only the notebook comparison.

## Building the paper and checking Lean

```sh
tectonic --untrusted --keep-logs jflat_foam_fullerenes.tex
```

The text and vector figure are in the same source file. The Lean build
uses its own pinned toolchain and manifest. Follow the [build and audit
instructions](../lean/README.md#reproduce-the-checks) for the independent
kernel replay and the list of native computations.
