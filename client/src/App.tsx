import { Switch, Route, Router } from "wouter";
import { Toaster } from "@/components/ui/toaster";
import { TooltipProvider } from "@/components/ui/tooltip";
import BooksIndex from "@/pages/books-index";
import BookHome from "@/pages/book-home";
import BookPartPage from "@/pages/book-part";
import Book2Home from "@/pages/book-2-home";
import NotFound from "@/pages/not-found";
import { PwaUpdate } from "@/components/pwa-update";
import { lazy, Suspense } from "react";

const BookChapterPage = lazy(() => import("@/pages/book-chapter"));
const Explore = lazy(() => import("@/pages/explore"));
const ProofScopePage = lazy(() => import("@/pages/proof-scope"));
const LeanSourcePage = lazy(() => import("@/pages/lean-source"));
const E8Explorer = lazy(() => import("@/pages/e8"));

// Support sub-path deploys (e.g. GitHub Pages at /Tessella/).
const routerBase = import.meta.env.BASE_URL.replace(/\/$/, "");

function AppRouter() {
  return (
    <Router base={routerBase}>
      <Switch>
        <Route path="/" component={BooksIndex} />
        <Route path="/book-1" component={BookHome} />
        <Route path="/book-1/part/:partId">
          {(params) => <BookPartPage key={params.partId} partId={params.partId} />}
        </Route>
        <Route path="/book-1/chapter/:chapterId">
          {(params) => (
            <Suspense fallback={<p role="status">Loading chapter...</p>}>
              <BookChapterPage key={params.chapterId} chapterId={params.chapterId} />
            </Suspense>
          )}
        </Route>
        <Route path="/book-1/explore">
          <Suspense fallback={<p role="status">Loading Explore...</p>}>
            <Explore />
          </Suspense>
        </Route>
        <Route path="/book-1/proof">
          <Suspense fallback={<p role="status">Loading Proof Scope...</p>}>
            <ProofScopePage />
          </Suspense>
        </Route>
        <Route path="/source/:module">
          <Suspense fallback={<p role="status">Loading Lean source...</p>}>
            <LeanSourcePage />
          </Suspense>
        </Route>
        <Route path="/book-2" component={Book2Home} />
        <Route path="/book-2/e8">
          <Suspense fallback={<p role="status">Loading E8 explorer...</p>}>
            <E8Explorer />
          </Suspense>
        </Route>
        <Route component={NotFound} />
      </Switch>
    </Router>
  );
}

function App() {
  return (
    <TooltipProvider>
      <Toaster />
      <PwaUpdate />
      <AppRouter />
    </TooltipProvider>
  );
}

export default App;
