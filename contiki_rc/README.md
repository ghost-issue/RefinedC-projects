# RefinedC proofs for Contiki-NG `memb` and `list`

`src/lib/{memb,list}.{c,h}` are Contiki-NG's files (commit `3381f7fd`) with RefinedC
annotations. `make source` checks that nothing else was changed. `make` proves all
functions, checks the sources, and lists the axioms used (none). It takes under a minute.

## What is proved

Every function has no undefined behaviour and meets its specification, for all inputs
that satisfy its preconditions. This is partial correctness: termination is not proved.

A list is modelled by the `list loc` of its nodes. It owns only their `next` fields;
callers keep the rest of each item.

| Function | Result |
|---|---|
| `list_init` | the list is `[]` |
| `list_head`, `list_tail` | first / last node, or `NULL`; the list is unchanged |
| `list_push`, `list_add` | `item` is moved or added to the front / the end |
| `list_pop`, `list_chop` | removes and returns the first / last node, or `NULL` |
| `list_remove` | the list without `item`; the caller owns `item` afterwards |
| `list_insert` | `newitem` directly after `previtem`, or at the front if `previtem` is `NULL` |
| `list_length`, `list_contains`, `list_item_next` | length / membership / next node |
| `list_copy` | `dest` points to the first node; `src` keeps the nodes |

A pool is modelled by its block layout, its address, and one `bool` per block. It owns
exactly the free blocks.

| Function | Result |
|---|---|
| `memb_init` | all blocks are free |
| `memb_alloc` | the first free block with its ownership, or `NULL` if there is none |
| `memb_free` | `0` and the block is free again, if `ptr` is an allocated block; `-1` and no change for a double free, `NULL`, or a pointer that is not a block |
| `memb_inmemb` | whether the pointer is inside the pool |
| `memb_numfree` | the number of free blocks |

`memb_client.c` is a verified caller: allocate, free, and a detected double free.

## Preconditions worth knowing

* `list_insert`: `previtem` must be in the list and differ from `newitem`. With
  `previtem == newitem` the item drops out of the list and points to itself.
* `list_push`, `list_add`, `list_remove`, `list_contains`: `item` is not `NULL`, and is
  either in this list or its `next` field is owned by the caller.
* `list_length`: at most `INT_MAX` elements (the counter is an `int`).
* `memb_*`: `size * num <= INT_MAX`, because C computes the product as an `int`.
* `memb_inmemb`: `ptr` points into (or just behind) the pool's own array. For other
  objects, C leaves `>=` and `<` on pointers undefined.
* `memb_*`: the pool has static storage, as with `MEMB()`.

`list.h` documents `list_tail` as returning the element after the first one. The code
returns the last element, and that is what is proved.

## What the result relies on

* RefinedC, Cerberus and Rocq, and their model of C with 64-bit pointers and `size_t`
  and 32-bit `int`. 16- and 32-bit targets are not covered.
* Sequential execution: no concurrent access, for example from interrupt handlers.
* The C library's `memset` behaves like `src/lib/memset.c`, which is proved to meet
  `include/memset_spec.h`.
* `include/contiki.h` and `include/sys/cc.h` are small stand-ins for the real headers.
* The macros `MEMB`, `LIST`, `LIST_STRUCT` and `LIST_STRUCT_INIT` are not verified.

## Layout

* `src/lib/proofs/{list,memb}/*_def.v`: definitions used in the specifications.
* `src/lib/proofs/{list,memb}/*_extra.v`, `common/ptr_eq.v`: proved typing rules that
  extend RefinedC, mainly for `==` on two live pointers and for traversing lists.
* `generated_*.v`: written by `refinedc check`; do not edit.

With this RefinedC version, two separate `rc::args` attributes on a function *declaration*
end up in reverse order. Use one `rc::args` per function.
