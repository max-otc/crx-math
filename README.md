# CRX mathematics: results and proofs

Max Guillabert (CRX) and C. Camelo (University of Warwick).

One folder per result. Statements, hypotheses, credits and prior work: the source repository named in each row.

## Erdős problems

Each folder under `erdos/` holds our Lean 4 proof of one result and the files `lake build` needs. Folders under `erdos/conditional/` prove the result from the hypothesis named in the source repository. Folders under `erdos/partial/` prove part of a route; the problem statement is not proved, and the source repository names the open parts. `erdos/1160/` holds a written proof and its computational appendix; it has no Lean proof.

Third-party Lean files are not copied. `fetch-alpoge.sh` downloads L. Alpöge's statement files, pinned in `Alpoge/SHA256SUMS`. OpenAI's openai/math library (Apache-2.0) is pinned in `OAI/SHA256SUMS`, with `OAI/PATCHES.md` where the source repository patches it.

| Problem | Folder | Source repository |
|---|---|---|
| [#20](https://www.erdosproblems.com/20) | [`erdos/20/`](erdos/20/) | [max-otc/crx-erdos-20](https://github.com/max-otc/crx-erdos-20) |
| [#52](https://www.erdosproblems.com/52) | [`erdos/formalisations/52/`](erdos/formalisations/52/) | [max-otc/crx-erdos-52](https://github.com/max-otc/crx-erdos-52) |
| [#137](https://www.erdosproblems.com/137) | [`erdos/137/`](erdos/137/) | [max-otc/crx-erdos-137](https://github.com/max-otc/crx-erdos-137) |
| [#142](https://www.erdosproblems.com/142) | [`erdos/142/`](erdos/142/) | [max-otc/crx-erdos-142](https://github.com/max-otc/crx-erdos-142) |
| [#145](https://www.erdosproblems.com/145) | [`erdos/145/`](erdos/145/) | [max-otc/crx-erdos-145](https://github.com/max-otc/crx-erdos-145) |
| [#174](https://www.erdosproblems.com/174) | [`erdos/174/`](erdos/174/) | [max-otc/crx-erdos-174](https://github.com/max-otc/crx-erdos-174) |
| [#208](https://www.erdosproblems.com/208) | [`erdos/208/`](erdos/208/) | [max-otc/crx-erdos-208](https://github.com/max-otc/crx-erdos-208) |
| [#212](https://www.erdosproblems.com/212) | [`erdos/212/`](erdos/212/) | [max-otc/crx-erdos-212](https://github.com/max-otc/crx-erdos-212) |
| [#213](https://www.erdosproblems.com/213) | [`erdos/partial/213/`](erdos/partial/213/) | [max-otc/crx-erdos-213](https://github.com/max-otc/crx-erdos-213) |
| [#291](https://www.erdosproblems.com/291) | [`erdos/conditional/291/`](erdos/conditional/291/) | [max-otc/crx-erdos-291](https://github.com/max-otc/crx-erdos-291) |
| [#324](https://www.erdosproblems.com/324) | [`erdos/conditional/324/`](erdos/conditional/324/) | [max-otc/crx-erdos-324](https://github.com/max-otc/crx-erdos-324) |
| [#367](https://www.erdosproblems.com/367) | [`erdos/conditional/367/`](erdos/conditional/367/) | [max-otc/crx-erdos-367](https://github.com/max-otc/crx-erdos-367) |
| [#373](https://www.erdosproblems.com/373) | [`erdos/373/`](erdos/373/) | [max-otc/crx-erdos-373](https://github.com/max-otc/crx-erdos-373) |
| [#393](https://www.erdosproblems.com/393) | [`erdos/formalisations/393/`](erdos/formalisations/393/) | [max-otc/crx-erdos-393](https://github.com/max-otc/crx-erdos-393) |
| [#462](https://www.erdosproblems.com/462) | [`erdos/conditional/462/`](erdos/conditional/462/) | [max-otc/crx-erdos-462](https://github.com/max-otc/crx-erdos-462) |
| [#507](https://www.erdosproblems.com/507) | [`erdos/507/`](erdos/507/) | [max-otc/crx-erdos-507](https://github.com/max-otc/crx-erdos-507) |
| [#535](https://www.erdosproblems.com/535) | [`erdos/535/`](erdos/535/) | [max-otc/crx-erdos-535](https://github.com/max-otc/crx-erdos-535) |
| [#600](https://www.erdosproblems.com/600) | [`erdos/formalisations/600/`](erdos/formalisations/600/) | [max-otc/crx-erdos-600](https://github.com/max-otc/crx-erdos-600) |
| [#655](https://www.erdosproblems.com/655) | [`erdos/655/`](erdos/655/) | [max-otc/crx-erdos-655](https://github.com/max-otc/crx-erdos-655) |
| [#770](https://www.erdosproblems.com/770) | [`erdos/770/`](erdos/770/) | [max-otc/crx-erdos-770](https://github.com/max-otc/crx-erdos-770) |
| [#782](https://www.erdosproblems.com/782) | [`erdos/conditional/782/`](erdos/conditional/782/) | [max-otc/crx-erdos-782](https://github.com/max-otc/crx-erdos-782) |
| [#802](https://www.erdosproblems.com/802) | [`erdos/802/`](erdos/802/) | [max-otc/crx-erdos-802](https://github.com/max-otc/crx-erdos-802) |
| [#881](https://www.erdosproblems.com/881) | [`erdos/881/`](erdos/881/) | [max-otc/crx-erdos-881](https://github.com/max-otc/crx-erdos-881) |
| [#885](https://www.erdosproblems.com/885) | [`erdos/conditional/885/`](erdos/conditional/885/) | [max-otc/crx-erdos-885](https://github.com/max-otc/crx-erdos-885) |
| [#886](https://www.erdosproblems.com/886) | [`erdos/886/`](erdos/886/) | [max-otc/crx-erdos-886](https://github.com/max-otc/crx-erdos-886) |
| [#887](https://www.erdosproblems.com/887) | [`erdos/887/`](erdos/887/) | [max-otc/crx-erdos-887](https://github.com/max-otc/crx-erdos-887) |
| [#935](https://www.erdosproblems.com/935) | [`erdos/conditional/935/`](erdos/conditional/935/) | [max-otc/crx-erdos-935](https://github.com/max-otc/crx-erdos-935) |
| [#936](https://www.erdosproblems.com/936) | [`erdos/formalisations/936/`](erdos/formalisations/936/) | [max-otc/crx-erdos-936](https://github.com/max-otc/crx-erdos-936) |
| [#977](https://www.erdosproblems.com/977) | [`erdos/977/`](erdos/977/) | [max-otc/crx-erdos-977](https://github.com/max-otc/crx-erdos-977) |
| [#1160](https://www.erdosproblems.com/1160) | [`erdos/1160/`](erdos/1160/) | [max-otc/crx-erdos-1160](https://github.com/max-otc/crx-erdos-1160) |
| [#1162](https://www.erdosproblems.com/1162) | [`erdos/1162/`](erdos/1162/) | [max-otc/crx-erdos-1162](https://github.com/max-otc/crx-erdos-1162) |
| RHShortPrimes | [`erdos/conditional/rh-short-primes/`](erdos/conditional/rh-short-primes/) | [max-otc/rh-short-primes](https://github.com/max-otc/rh-short-primes) |

## Topology

Each folder under `topology/` holds a note (PDF and TeX source), a Python verifier and Lean 4 checks, as in the source repository. Author and credits: the folder's README.

| Result | Folder | Source repository |
|---|---|---|
| Counterexample to Alpert–Manin Theorem 9.7 for odd primes | [`topology/alpert-manin-thm97/`](topology/alpert-manin-thm97/) | [max-otc/alpert-manin-thm97-note](https://github.com/max-otc/alpert-manin-thm97-note) |
