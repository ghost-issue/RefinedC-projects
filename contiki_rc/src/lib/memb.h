/*
 * Copyright (c) 2004, Swedish Institute of Computer Science.
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions
 * are met:
 * 1. Redistributions of source code must retain the above copyright
 *    notice, this list of conditions and the following disclaimer.
 * 2. Redistributions in binary form must reproduce the above copyright
 *    notice, this list of conditions and the following disclaimer in the
 *    documentation and/or other materials provided with the distribution.
 * 3. Neither the name of the Institute nor the names of its contributors
 *    may be used to endorse or promote products derived from this software
 *    without specific prior written permission.
 *
 * THIS SOFTWARE IS PROVIDED BY THE INSTITUTE AND CONTRIBUTORS ``AS IS'' AND
 * ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED.  IN NO EVENT SHALL THE INSTITUTE OR CONTRIBUTORS BE LIABLE
 * FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
 * DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS
 * OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION)
 * HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT
 * LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY
 * OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF
 * SUCH DAMAGE.
 *
 * This file is part of the Contiki operating system.
 *
 * Author: Adam Dunkels <adam@sics.se>
 *
 */

/**
 * \addtogroup mem
 * @{
 */


/**
 * \defgroup memb memb: Memory block management functions
 *
 * The memory block allocation routines provide a simple yet powerful
 * set of functions for managing a set of memory blocks of fixed
 * size. A set of memory blocks is statically declared with the
 * MEMB() macro. Memory blocks are allocated from the declared
 * memory by the memb_alloc() function, and are deallocated with the
 * memb_free() function.
 *
 * @{
 */


/**
 * \file
 *         Memory block allocation routines.
 * \author
 *         Adam Dunkels <adam@sics.se>
 *
 */

#ifndef MEMB_H_
#define MEMB_H_

#include <stdbool.h>
#include <stddef.h>
#include "sys/cc.h"

/**
 * Declare a memory block.
 *
 * This macro is used to statically declare a block of memory that can
 * be used by the block allocation functions. The macro statically
 * declares a C array with a size that matches the specified number of
 * blocks and their individual sizes.
 *
 * Example:
 \code
MEMB(connections, struct connection, 16);
 \endcode
 *
 * \param name The name of the memory block (later used with
 * memb_init(), memb_alloc() and memb_free()).
 *
 * \param structure The name of the struct that the memory block holds
 *
 * \param num The total number of memory chunks in the block.
 *
 */
#define MEMB(name, structure, num) \
        static bool CC_CONCAT(name,_memb_used)[num]; \
        static structure CC_CONCAT(name,_memb_mem)[num]; \
        static struct memb name = {sizeof(structure), num, \
                                          CC_CONCAT(name,_memb_used), \
                                          (void *)CC_CONCAT(name,_memb_mem)}

//@rc::import memb_def from contiki.lib.src.lib.memb

struct [[rc::refined_by("ly : layout", "mem : loc", "used : {list bool}")]]
       [[rc::constraints("{0 < ly_size ly}", "{ly_size ly * length used ≤ max_int i32}",
                         "[loc_in_bounds mem (ly_size ly * length used)]", "[alloc_global mem]")]]
memb {
  [[rc::field("{ly_size ly} @ int<u16>")]]
  unsigned short size;
  [[rc::field("{length used} @ int<u16>")]]
  unsigned short num;
  [[rc::field("&own<array<bool_layout, {used `at_type` builtin_boolean}>>")]]
  bool *used;
  [[rc::field("mem @ &own<memb_blocks<ly, used>>")]]
  void *mem;
};

/**
 * Initialize a memory block that was declared with MEMB().
 *
 * \param m A set of memory blocks previously declared with MEMB().
 */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "num : nat")]]
[[rc::args("m @ &own<struct<struct_memb, {ly_size ly} @ int<u16>, num @ int<u16>, "
           "&own<uninit<{mk_array_layout bool_layout num}>>, mem @ &own<uninit<{mk_array_layout ly num}>>>>")]]
[[rc::requires("{0 < ly_size ly}", "{layout_wf ly}", "{ly_size ly * num ≤ max_int i32}", "[alloc_global mem]")]]
[[rc::ensures("own m : {(ly, mem, replicate num false)} @ memb")]]
void  memb_init(struct memb *m);

/**
 * Allocate a memory block from a block of memory declared with MEMB().
 *
 * \param m A set of memory blocks previously declared with MEMB().
 */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "used : {list bool}")]]
[[rc::args("m @ &own<{(ly, mem, used)} @ memb>")]]
[[rc::exists("o : {option nat}")]]
[[rc::returns("o @ optionalO<λ i : nat. {mem offset{ly}ₗ i} @ &own<uninit<ly>>>")]]
[[rc::ensures("{o = first_free used}", "own m : {(ly, mem, alloc_block o used)} @ memb")]]
void *memb_alloc(struct memb *m);

/**
 * Deallocate a memory block from a memory block previously declared
 * with MEMB().
 *
 * \param m m A set of memory blocks previously declared with MEMB().
 *
 * \param ptr A pointer to the memory block that is to be deallocated.
 *
 * \return error code, should be 0 if successfully deallocated or -1 if the
 * pointer "ptr" did not point to a legal memory block.
 */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "used : {list bool}", "p : loc", "a : free_arg")]]
[[rc::args("m @ &own<{(ly, mem, used)} @ memb>", "p @ &own<{memb_ptr ly mem (length used) a}>")]]
[[rc::requires("{free_arg_ok a used}")]]
[[rc::returns("{free_ret a} @ int<i32>")]]
[[rc::ensures("own m : {(ly, mem, free_block a used)} @ memb")]]
int  memb_free(struct memb *m, void *ptr);

/**
 * Check if a given address is within a memory area previously
 * declared with MEMB().
 *
 * \param m m A set of memory blocks previously declared with MEMB().
 *
 * \param ptr A pointer to the address to check
 *
 * \return 1 if the address is part of the memory block; otherwise 0
 */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "used : {list bool}", "off : Z")]]
[[rc::args("m @ &own<{(ly, mem, used)} @ memb>", "{mem +ₗ off} @ &own<place<{mem +ₗ off}>>")]]
[[rc::requires("[loc_in_bounds (mem +ₗ off) 0]")]]
[[rc::returns("{bool_decide (0 ≤ off < ly_size ly * length used)} @ boolean<i32>")]]
[[rc::ensures("own m : {(ly, mem, used)} @ memb")]]
int memb_inmemb(struct memb *m, void *ptr);

/**
 * Count free memory blocks
 *
 * \param m m A set of memory blocks previously declared with MEMB().
 *
 * \return the number of free (available) memory blocks
 */
[[rc::parameters("m : loc", "ly : layout", "mem : loc", "used : {list bool}")]]
[[rc::args("m @ &own<{(ly, mem, used)} @ memb>")]]
[[rc::returns("{count_free used} @ int<size_t>")]]
[[rc::ensures("own m : {(ly, mem, used)} @ memb")]]
size_t memb_numfree(struct memb *m);

/** @} */
/** @} */

#endif /* MEMB_H_ */
